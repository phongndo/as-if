"""Ask Alive2 whether each square-root and quotient fold refines its source.

One query per predicate, type, threshold and shape. Inputs may be undef or
poison unless marked noundef. A timeout is unknown. Every planted defect must
be refuted with a counterexample. See docs/refinement.md. Run inside
`nix develop .#alive` after building the plugin.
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
    if q.shape == "loop":
        # One value outside, one comparison per iteration. The pass puts its
        # freeze inside the loop, so iterations can choose differently.
        return f"""define i1 @f({args}) {{
entry:
  {op}
  br label %loop
loop:
  %i = phi i1 [ false, %entry ], [ true, %loop ]
  %s = phi i1 [ false, %entry ], [ %n, %loop ]
  %r = fcmp {q.pred} {t} %q, {c}
  %n = xor i1 %s, %r
  br i1 %i, label %exit, label %loop
exit:
  ret i1 %n
}}
{declare}"""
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
    found = re.search(r"  (%\S+) = freeze \S+ (%\S+)\n", ir)
    if not found:
        raise ValueError("no freeze to drop\n" + ir)
    ir = ir.replace(found[0], "")
    return re.sub(re.escape(found[1]) + r"(?![\w.])", found[2], ir)


def limit():
    resource.setrlimit(resource.RLIMIT_AS, (6 << 30, 6 << 30))


def ask(q, seconds, folder):
    before = source(q)
    after = subprocess.run(
        ["opt", f"-load-pass-plugin={PLUGIN}", f"-passes={q.pipeline}", "-verify-each", "-S"],
        input=before, text=True, capture_output=True, check=True,
    ).stdout  # fmt: skip
    if re.search(r"llvm\.sqrt\S*\(.*%x|fdiv", after.split("\ndeclare")[0]):
        return {"query": q.name, "verdict": "declined", "seconds": 0}
    if q.shape == "choice":
        before, after = share(q, after), observe(q, plant(q, after))
    else:
        before = loose(q) if q.shape == "poison" else before
        after = plant(q, after)
    stem = folder / re.sub(r"\W+", "-", q.name)
    a, b = stem.with_suffix(".src.ll"), stem.with_suffix(".tgt.ll")
    a.write_text(before)
    b.write_text(after)
    command = ["alive-tv", f"--smt-to={seconds * 1000}"]
    if q.shape == "loop":
        command += ["--src-unroll=2", "--tgt-unroll=2"]
    start = time.monotonic()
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
        "query": q.name,
        "verdict": verdict(text),
        "seconds": round(time.monotonic() - start, 1),
    }


def verdict(text):
    counts = {
        k: int(n)
        for n, k in re.findall(
            r"^\s+(\d+) (correct|incorrect|failed-to-prove|Alive2 errors)",
            text,
            re.MULTILINE,
        )
    }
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
        for shape in ("vector", "loop", "shared"):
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


def report(asked, rows):
    """Print what is not proved and a tally. Fail on an unexpected verdict."""
    if [q.name for q in asked] != [r["query"] for r in rows]:
        raise ValueError("the record does not hold the planned queries")
    bad, tally = [], {}
    for q, row in zip(asked, rows):
        what = f"planted defects, {q.shape}" if q.defect else f"{q.fold} {q.shape}"
        found = tally.setdefault((what, q.ty), {})
        found.setdefault(row["verdict"], []).append(row["seconds"])
        if row["verdict"] != ("incorrect" if q.defect else "correct"):
            print(f"{row['verdict']}: {q.name}")
        # A planted defect must be refuted, and no real fold may be.
        if (row["verdict"] == "incorrect") != bool(q.defect):
            bad.append(q.name)
    for (what, ty), found in tally.items():
        text = ", ".join(f"{len(v)} {k}" for k, v in found.items())
        print(f"{what} {ty}: {text}, slowest {max(map(max, found.values()))} s")
    if bad:
        sys.exit("unexpected verdict: " + ", ".join(bad))


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument(
        "--seconds", type=int, default=20, help="limit for one solver query"
    )
    parser.add_argument("--jobs", type=int, default=min(16, os.cpu_count() or 1))
    parser.add_argument(
        "--only", default="", help="regular expression over query names"
    )
    parser.add_argument("--write", type=Path, help="write the verdicts as JSON lines")
    parser.add_argument("--read", type=Path, help="check a record without Alive2")
    args = parser.parse_args()
    asked = [q for q in (*defects(), *queries()) if re.search(args.only, q.name)]
    if args.read:
        report(asked, [json.loads(r) for r in args.read.read_text().splitlines()])
        return
    folder = Path(tempfile.mkdtemp(prefix="refine-", dir="build"))
    with ThreadPoolExecutor(args.jobs) as pool:
        rows = list(pool.map(lambda q: ask(q, args.seconds, folder), asked))
    print(f"logs in {folder}")
    if args.write:
        args.write.write_text("".join(json.dumps(r) + "\n" for r in rows))
    report(asked, rows)


if __name__ == "__main__":
    main()
