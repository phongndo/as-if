"""Ask Alive2 whether each square-root and quotient fold refines its source.

One query per predicate, type, threshold and shape. Inputs may be undef or
poison unless marked noundef. A timeout is unknown. Every planted defect must
be refuted with a counterexample. See docs/refinement.md. Run inside
`nix develop .#alive` after building the plugin.

With --solver bitwuzla, Alive2 only writes its proof obligations, and Bitwuzla
decides each of them.
"""

import argparse
import json
import os
import re
import resource
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path

from refinement_record import check_time, read_rows
from roots import PLUGIN
from roots import PREDS as ALL

SUFFIX = {"half": "f16", "bfloat": "bf16", "float": "f32", "double": "f64"}
# Words of thresholds. "wide" exceeds every finite root, so sqrt(x) == wide is
# never true and two independent choices of an undef x would be visible.
WORDS = {
    "half": {"0.3": 0x34CD, "0.5": 0x3800, "1": 0x3C00, "2": 0x4000, "wide": 0x7800},
    "bfloat": {"0.3": 0x3E9A, "0.5": 0x3F00, "1": 0x3F80, "2": 0x4000, "wide": 0x7F00},
    "float": {
        "0.3": 0x3E99999A,
        "0.5": 0x3F000000,
        "1": 0x3F800000,
        "2": 0x40000000,
        "wide": 0x7F000000,
    },
    "double": {
        "0.3": 0x3FD3333333333333,
        "0.5": 0x3FE0000000000000,
        "1": 0x3FF0000000000000,
        "2": 0x4000000000000000,
        "wide": 0x7FE0000000000000,
    },
}
# Every predicate but false and true, which need no operand.
PREDS = [p for p in ALL if p not in ("false", "true")]
UNROLL = ("--src-unroll=2", "--tgt-unroll=2")


@dataclass(frozen=True)
class Query:
    fold: str
    ty: str
    pred: str
    c: str
    shape: str = "scalar"
    defect: str = ""

    @property
    def name(self):
        return " ".join(
            filter(
                None, (self.fold, self.ty, self.pred, self.c, self.shape, self.defect)
            )
        )

    @property
    def pipeline(self):
        return "as-if" if self.fold == "root" else "as-if-divide"


def literal(ty, name):
    # f0x is the bit pattern of any LLVM 23 floating-point type.
    return f"f0x{WORDS[ty][name]:0{4 if ty in ('half', 'bfloat') else 8 if ty == 'float' else 16}X}"


def loop(args, before, compare):
    """One value outside, one comparison per iteration, and both bits as the result.

    The pass puts its freeze inside the loop, so iterations can choose differently.
    Their exclusive or would be false for every defined input, right or wrong.
    """
    return f"""define i2 @f({args}) {{
entry:
{before}
  br label %loop
loop:
  %i = phi i1 [ false, %entry ], [ true, %loop ]
  %s = phi i2 [ 0, %entry ], [ %n, %loop ]
{compare}
  %bit = zext i1 %r to i2
  %old = shl i2 %s, 1
  %n = or i2 %old, %bit
  br i1 %i, label %exit, label %loop
exit:
  ret i2 %n
}}
"""


def source(q):
    n = 2 if q.shape == "vector" else 0
    t = f"<{n} x {q.ty}>" if n else q.ty
    b = f"<{n} x i1>" if n else "i1"
    c = literal(q.ty, q.c)
    if n:
        c = f"splat ({q.ty} {c})"
    param = t + (" noundef" if q.shape == "noundef" else "")
    sfx = (f"v{n}" if n else "") + SUFFIX[q.ty]
    if q.fold == "divide":
        args, op = f"{param} %x, {param} %y", f"%q = fdiv {t} %x, %y"
    else:
        args, op = f"{param} %x", f"%q = call {t} @llvm.sqrt.{sfx}({t} %x)"
    declare = "" if q.fold == "divide" else f"declare {t} @llvm.sqrt.{sfx}({t})\n"
    if q.shape == "both iterations":
        return loop(args, f"  {op}", f"  %r = fcmp {q.pred} {t} %q, {c}") + declare
    if q.shape == "shared":
        # The input has another use, which keeps the unfrozen value.
        return f"""define i1 @f({args}) {{
  {op}
  %r = fcmp {q.pred} {t} %q, {c}
  %o = fcmp ogt {t} %x, {c}
  %n = xor i1 %r, %o
  ret i1 %n
}}
{declare}"""
    return f"""define {b} @f({args}) {{
  {op}
  %r = fcmp {q.pred} {t} %q, {c}
  ret {b} %r
}}
{declare}"""


# Two questions about undef and poison that contain no root or division. Lean
# equates the pass output with the source on defined words. The source uses each
# input once, so separate observations of an undef result are independent, and
# it is enough that
#   choice: one observation of the output is possible for the source, and
#   poison: the output is poison only if an input is.


def observe(q, ir):
    """Freeze the result: one observation."""
    head, result = ir.split("  ret i1 ", 1)
    result, tail = result.split("\n", 1)
    return f"{head}  %seen = freeze i1 {result}\n  ret i1 %seen\n{tail}"


def share(q, ir):
    """The output on one choice of each input, or any bit if one is poison."""
    ir = drop_freeze(ir)
    head, body = ir.split("{\n", 1)
    body, tail = body.split("\n}\n", 1)
    x, y = ("x", "y") if q.fold == "divide" else ("x", "x")
    top = ""
    for v in sorted({x, y}):
        body = re.sub(rf"%{v}(?![\w.])", f"%{v}.once", body)
        top += f"  %{v}.once = freeze {q.ty} %{v}\n"
    # The and is false for undef. Only poison passes through it.
    top += f"  %any = fcmp uno {q.ty} %{x}, %{y}\n  %clean = and i1 %any, false\n"
    body, result = body.rsplit("  ret i1 ", 1)
    bottom = f"  %result = or i1 {result}, %clean\n  ret i1 %result"
    return observe(q, head + "{\n" + top + body + bottom + "\n}\n" + tail)


def loose(q):
    """Undef, or poison if an input is."""
    x, y = ("x", "y") if q.fold == "divide" else ("x", "x")
    args = ", ".join(f"{q.ty} %{v}" for v in sorted({x, y}))
    return f"""define i1 @f({args}) {{
  %any = fcmp uno {q.ty} %{x}, %{y}
  %clean = and i1 %any, false
  %r = or i1 undef, %clean
  ret i1 %r
}}
"""


def once(pattern, new, text):
    text, n = re.subn(pattern, new, text, count=1)
    if n != 1:
        raise ValueError(f"defect does not apply: {pattern}\n{text}")
    return text


def plant(q, ir):
    if q.defect == "unfrozen":
        return drop_freeze(ir)
    if q.defect == "strict":
        return once(r"fcmp ole", "fcmp olt", ir)
    if q.defect == "negative":
        # Lose the guard which rejects x < 0.
        return once(r"fcmp oge (\w+ %\S+), 0.0+e\+00", r"fcmp ord \1, 0.0", ir)
    if q.defect == "inclusive":
        return once(r"fcmp ogt", "fcmp oge", ir)
    if q.defect == "nnan":
        return once(r"fcmp (o\w\w)", r"fcmp nnan \1", ir)
    if q.defect == "unsigned":
        # Lose the sign that moves from the divisor to the dividend.
        return once(r"xor (i\d+ %\S+), %\S+", r"xor \1, 0", ir)
    return ir


def drop_freeze(ir):
    found = re.search(r"  (%\S+) = freeze (?:<[^>]+>|\S+) (%\S+)\n", ir)
    if not found:
        raise ValueError("no freeze to drop\n" + ir)
    ir = ir.replace(found[0], "")
    return re.sub(re.escape(found[1]) + r"(?![\w.])", found[2], ir)


def limit():
    # macOS has no such limit. Both solvers also keep one of their own.
    if sys.platform != "darwin":
        resource.setrlimit(resource.RLIMIT_AS, (6 << 30, 6 << 30))


# What Alive2 asks. The first group must be satisfiable, or the refinement would be
# vacuous. Each of the second group must have no solution. Alive2 simplifies some
# obligations to false and does not write those.
POSSIBLE = {"pre", "ub_src", "return_src", "return_tgt"}
REFINES = {"ub", "retdom", "poison", "undef", "value", "memory"}


def obligations(stem, command, seconds):
    """Let Alive2 write the obligations and Bitwuzla decide them."""
    folder = stem.with_suffix(".smt")
    folder.mkdir()
    try:
        run = subprocess.run(
            [*command, "--skip-smt", "--smt-stats", f"--smt-bench={folder}"],
            check=False,
            text=True,
            capture_output=True,
            timeout=max(120, seconds),
            preexec_fn=limit,
        )
    except subprocess.TimeoutExpired:
        return "timeout", {"unwritten": "timeout"}
    text = run.stdout + run.stderr
    said = set(re.findall(r"(?:ERROR|WARNING): (.*)", text)) - {"Skip"}
    skipped = re.search(r"^Num skips: +(\d+)$", text, re.MULTILINE)
    invalid = re.search(r"^Num invalid: +0$", text, re.MULTILINE)
    # Alive2 declares each function that it does not model, such as an x86 intrinsic. It
    # reports the approximation only after solving, which is skipped here.
    said |= {
        f"Unknown libcall: {f}"
        for f in re.findall(r"^declare .*?(@[\w.]+)", text, re.MULTILINE)
    }
    if said or not skipped or not invalid:
        return "unknown: " + ("; ".join(sorted(said)) or "no statistics"), {}
    files = sorted(folder.glob("*.smt2"))
    # Alive2 writes no file when it simplifies an obligation to true or to false. It
    # counts the former as skipped and settles the latter. `pre` and `ub_src` may be
    # true. Any other obligation that is true is a violation for every input.
    known = {f.stem.rsplit("_", 1)[0] for f in files}
    if int(skipped[1]) - len(files) > len({"pre", "ub_src"} - known):
        return "incorrect", {"unwritten": "sat"}
    found = {}
    for file in files:
        # The file name is the obligation, an underscore and a random word.
        name = file.stem.rsplit("_", 1)[0]
        if name in found or name not in POSSIBLE | REFINES:
            raise ValueError(f"unexpected obligation {file.name}")
        try:
            done = subprocess.run(
                ["bitwuzla", "--memory-limit", "5000", file],
                check=False,
                text=True,
                capture_output=True,
                timeout=seconds,
                preexec_fn=limit,
            )
            answer = done.stdout.strip()
            if answer not in ("sat", "unsat"):
                answer = "memory" if "alloc" in done.stderr else "unknown"
                # Alive2 may write fp.to_ieee_bv, which only z3 has.
                if "[error]" in done.stdout + done.stderr:
                    answer = "unread"
        except subprocess.TimeoutExpired:
            answer = "timeout"
        found[name] = answer
    return decide(found), found


def decide(found):
    """The verdict from the answers. Everything but a full proof is not `correct`."""
    if any(found[n] == "unsat" for n in POSSIBLE & set(found)):
        return "unknown: vacuous"
    answers = {found[n] for n in REFINES & set(found)}
    for bad, name in (
        ("sat", "incorrect"),
        ("timeout", "timeout"),
        ("memory", "memory"),
        ("unread", "unknown: unread"),
    ):
        if bad in answers:
            return name
    if answers - {"unsat"} or any(found[n] != "sat" for n in POSSIBLE & set(found)):
        return "unknown: undecided"
    return "correct"


def transform(ir, pipeline):
    return subprocess.run(
        ["opt", f"-load-pass-plugin={PLUGIN}", f"-passes={pipeline}", "-verify-each", "-S"],
        input=ir, text=True, capture_output=True, check=True,
    ).stdout  # fmt: skip


def ask(q, seconds, folder, solver="z3"):
    before = source(q)
    after = transform(before, q.pipeline)
    if re.search(r"llvm\.sqrt\S*\(.*%x|fdiv", after.split("\ndeclare")[0]):
        return {"query": q.name, "verdict": "declined", "seconds": 0}
    if q.shape == "choice":
        before, after = share(q, after), observe(q, plant(q, after))
    else:
        before = loose(q) if q.shape == "poison" else before
        after = plant(q, after)
    options = UNROLL if q.shape == "both iterations" else ()
    return settle(q.name, before, after, seconds, folder, solver, options)


def settle(name, before, after, seconds, folder, solver, options=()):
    """Ask one solver whether `after` refines `before`. Return a line of the record."""
    stem = folder / re.sub(r"\W+", "-", name)
    a, b = stem.with_suffix(".src.ll"), stem.with_suffix(".tgt.ll")
    a.write_text(before)
    b.write_text(after)
    command = ["alive-tv", *options]
    start = time.monotonic()
    if solver == "bitwuzla":
        found, answers = obligations(stem, [*command, a, b], seconds)
        return {
            "query": name,
            "verdict": found,
            "seconds": round(time.monotonic() - start, 1),
            "obligations": answers,
        }
    command += [f"--smt-to={seconds * 1000}"]
    try:
        # One function can need several queries, each with its own limit.
        run = subprocess.run(
            [*command, a, b],
            check=False,
            text=True,
            capture_output=True,
            timeout=2 * seconds + 10,
            preexec_fn=limit,
        )
        text = run.stdout + run.stderr
    except subprocess.TimeoutExpired:
        text = "wall-clock limit"
    stem.with_suffix(".log").write_text(text)
    return {
        "query": name,
        "verdict": verdict(text),
        "seconds": round(time.monotonic() - start, 1),
    }


def verdict(text):
    counts = {}
    for n, key in re.findall(
        r"^\s+(\d+) (correct|incorrect|failed-to-prove|Alive2 errors)",
        text,
        re.MULTILINE,
    ):
        if key in counts:
            raise ValueError(f"duplicate Alive2 summary: {key}")
        counts[key] = int(n)
    # Alive2 replaces what it does not model, such as an x86 intrinsic, by an unknown call.
    gaps = re.findall(r"^ - (.*)|^WARNING: (.*)", text, re.MULTILINE)
    if gaps:
        return "unknown: " + "; ".join(sorted({a or b for a, b in gaps}))
    if counts == {
        "correct": 1,
        "incorrect": 0,
        "failed-to-prove": 0,
        "Alive2 errors": 0,
    }:
        return "correct"
    if counts.get("incorrect"):
        return "incorrect"
    if text == "wall-clock limit" or "Timeout" in text:
        return "timeout"
    if "out of memory" in text.lower() or "bad_alloc" in text:
        return "memory"
    found = re.search(r"ERROR: (.*)", text)
    return "unknown: " + (found[1] if found else "no verdict")


def queries():
    for ty in SUFFIX:
        # The pass declines a bfloat input that could be undef.
        shape = "noundef" if ty == "bfloat" else "scalar"
        for c in ("2", "0.3", "wide"):
            for p in PREDS:
                yield Query("root", ty, p, c, shape)
        for c in ("1", "0.5", "0.3"):
            for p in ("ogt", "oge", "ult", "ule"):
                yield Query("divide", ty, p, c)
    for ty in SUFFIX:
        for shape in ("choice", "poison"):
            for c in ("2", "0.3", "wide"):
                for p in PREDS if ty != "bfloat" else ():
                    yield Query("root", ty, p, c, shape)
            for c in ("1", "0.5", "0.3"):
                for p in ("ogt", "oge", "ult", "ule"):
                    yield Query("divide", ty, p, c, shape)
    for ty in ("half", "float"):
        for shape in ("vector", "both iterations", "shared"):
            for p in ("olt", "oeq", "uge"):
                yield Query("root", ty, p, "2", shape)
            yield Query("divide", ty, "ogt", "1", shape)


def defects():
    for ty in ("half", "float", "double"):
        yield Query("root", ty, "oeq", "wide", "choice", "unfrozen")
        yield Query("root", ty, "olt", "2", "poison", "nnan")
        yield Query("divide", ty, "ogt", "1", "choice", "unsigned")
        yield Query("divide", ty, "ogt", "1", "poison", "nnan")
    for ty in ("half", "float"):
        yield Query("root", ty, "oeq", "wide", defect="unfrozen")
        yield Query("root", ty, "olt", "2", defect="strict")
        yield Query("root", ty, "olt", "2", defect="negative")
        yield Query("divide", ty, "ogt", "1", defect="inclusive")
        yield Query("divide", ty, "ogt", "1", defect="unsigned")
        for shape in ("vector", "both iterations", "shared"):
            yield Query("root", ty, "olt", "2", shape, "strict")
            yield Query("divide", ty, "ogt", "1", shape, "inclusive")
    yield Query("root", "bfloat", "olt", "2", "noundef", "strict")
    yield Query("divide", "bfloat", "ogt", "1", defect="inclusive")
    yield Query("root", "double", "olt", "2", defect="strict")
    yield Query("divide", "double", "ogt", "1", defect="inclusive")


SETTLED = ("correct", "incorrect", "declined")
# The loop once returned the exclusive or of its two comparisons. That is false for each
# defined input, so a wrong comparison passed. "both iterations" replaces those queries.
RETIRED = re.compile(r"(root|divide) (half|float) \w+ [12] loop")


def check_record(rows):
    """Check every solver's report, including rows another solver supersedes."""
    if not rows:
        raise ValueError("empty refinement record")
    bitwuzla = any("obligations" in row for row in rows)
    for row in rows:
        check_time(row)
        name = row.get("query")
        answer = row.get("verdict")
        if not isinstance(name, str) or not name.strip():
            raise ValueError("missing refinement query")
        if not isinstance(answer, str) or not (
            answer in (*SETTLED, "timeout", "memory")
            or re.fullmatch(r"unknown: \S.*", answer)
        ):
            raise ValueError(f"unknown verdict for {name}: {answer!r}")
        fields = {"query", "verdict", "seconds"}
        if bitwuzla and answer != "declined":
            fields.add("obligations")
        if row.keys() != fields or (answer == "declined" and row["seconds"] != 0):
            raise ValueError(f"inconsistent refinement record for {name}")
        if "obligations" not in row:
            continue
        found = row["obligations"]
        # Alive2 can simplify away a violation or stop before writing files.
        # These records have no normal SMT responses to combine.
        if found == {"unwritten": "sat"}:
            expected = "incorrect"
        elif found == {"unwritten": "timeout"}:
            expected = "timeout"
        elif found == {} and answer.startswith("unknown: "):
            continue
        else:
            if not isinstance(found, dict) or found.keys() - (POSSIBLE | REFINES):
                raise ValueError(f"invalid obligation name for {name}")
            allowed = ("sat", "unsat", "timeout", "memory", "unknown", "unread")
            if any(value not in allowed for value in found.values()):
                raise ValueError(f"invalid solver response for {name}")
            expected = decide(found)
        if expected != answer:
            raise ValueError(f"obligations give {expected}, not {answer} for {name}")


def merge(asked, records):
    """One line per query from the records of several solvers.

    A record may leave queries out, but together they must hold every planned one and
    no other. Two verdicts that contradict each other are an error.
    """
    lines = {q.name: [] for q in asked}
    if not lines or len(lines) != len(asked):
        raise ValueError("empty or duplicate query plan")
    for rows in records:
        check_record(rows)
        if len({r["query"] for r in rows}) != len(rows):
            raise ValueError("a record holds one query twice")
        for row in rows:
            if RETIRED.fullmatch(row["query"]):
                print(f"retired, not counted: {row['query']}")
                continue
            if row["query"] not in lines:
                raise ValueError(f"not a planned query: {row['query']}")
            lines[row["query"]].append(row)
    rows = []
    for name, found in lines.items():
        if not found:
            raise ValueError(f"no record of {name}")
        settled = [r for r in found if r["verdict"] in SETTLED]
        if len({r["verdict"] for r in settled}) > 1:
            raise ValueError(f"the solvers disagree on {name}")
        rows.append(max(settled or found, key=lambda r: r["seconds"]))
    return rows


def report(asked, rows):
    """Print what is not proved and a tally. Fail on an unexpected verdict."""
    if not asked or [q.name for q in asked] != [r["query"] for r in rows]:
        raise ValueError("the record does not hold the planned queries")
    bad, tally = [], {}
    # A defect that no solver finds must at least be refuted at one fixed input.
    shown = {
        (q.fold, q.ty, q.defect)
        for q, row in zip(asked, rows)
        if q.shape == "witness" and q.defect and row["verdict"] == "incorrect"
    }
    for q, row in zip(asked, rows):
        what = f"planted defects, {q.shape}" if q.defect else f"{q.fold} {q.shape}"
        found = tally.setdefault((what, q.ty), {})
        found.setdefault(row["verdict"], []).append(row["seconds"])
        if row["verdict"] != ("incorrect" if q.defect else "correct"):
            print(f"{row['verdict']}: {q.name}")
        # A planted defect must be refuted, and no real fold may be.
        if (row["verdict"] == "incorrect") != bool(q.defect):
            known = (q.fold, q.ty, q.defect) in shown and row["verdict"] != "correct"
            if q.defect and known:
                print("  refuted only at a fixed input")
            else:
                bad.append(q.name)
    for (what, ty), found in tally.items():
        text = ", ".join(f"{len(v)} {k}" for k, v in found.items())
        print(f"{what} {ty}: {text}, slowest {max(map(max, found.values()))} s")
    if bad:
        sys.exit("unexpected verdict: " + ", ".join(bad))


def main(planned, ask, doc):
    parser = argparse.ArgumentParser(
        description=doc, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument(
        "--seconds", type=int, default=20, help="limit for one solver query"
    )
    parser.add_argument("--solver", choices=("z3", "bitwuzla"), default="z3")
    parser.add_argument("--jobs", type=int, default=min(16, os.cpu_count() or 1))
    parser.add_argument(
        "--only", default="", help="regular expression over query names"
    )
    parser.add_argument("--write", type=Path, help="write the verdicts as JSON lines")
    parser.add_argument(
        "--read", type=Path, nargs="+", help="check records together, without Alive2"
    )
    args = parser.parse_args()
    asked = [q for q in planned if re.search(args.only, q.name)]
    if not asked:
        parser.error("no queries matched")
    if len({q.name for q in asked}) != len(asked):
        raise ValueError("two queries share a name")
    if args.read:
        records = [read_rows(path) for path in args.read]
        report(asked, merge(asked, records))
        return
    folder = Path(tempfile.mkdtemp(prefix="refine-", dir="build"))
    with ThreadPoolExecutor(args.jobs) as pool:
        rows = list(
            pool.map(lambda q: ask(q, args.seconds, folder, args.solver), asked)
        )
    print(f"logs in {folder}")
    check_record(rows)
    if args.write:
        args.write.write_text("".join(json.dumps(r) + "\n" for r in rows))
    report(asked, rows)


if __name__ == "__main__":
    main([*defects(), *queries()], ask, __doc__)
