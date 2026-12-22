"""Ask Alive2 whether whole loops from LinRec refine their source.

The pass runs with blocks of four elements. Trip counts are constants, so stock
LLVM passes can flatten both loops before the query. Those passes also simplify,
so a query cannot see an error that they remove. Input and output may overlap in
any way. Every planted defect must be refuted. A timeout is unknown, not a pass.

Alive2 lets the function's memory hold poison but never undef. So some queries
take the elements as arguments and store them in a local array first, so there
input and output are apart. One element may be undef, because queries with more
do not end. Start values are always defined.
Run inside `nix develop .#alive` after `make build/LinRec.so`.
"""

import argparse
import json
import re
import subprocess
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from exact_refine import FLATTEN, classify, limit, opt

PLUGIN = Path("build/LinRec.so").resolve()
PASSES = "as-if-lin-rec-small"

LOOP = """define {result} @f({args}) {{
entry:
{stores}  br label %body
body:
  %i = phi i64 [ 0, %entry ], [ %next, %body ]
{phis}{term}
  %next = add nuw i64 %i, 1
  %done = icmp eq i64 %next, {trips}
  br i1 %done, label %exit, label %body
exit:
{end}}}
"""
LOAD = """  %p = getelementptr inbounds i8, ptr %a, i64 %i
  %x = load i8, ptr %p, align 1
"""
STORE = """  %q = getelementptr inbounds i8, ptr %b, i64 %i
  store i8 {}, ptr %q, align 1
"""
# Name: (types of the states, elements in one iteration, code)
TERMS = {
    "horner": (["i8"], 1, LOAD + "  %m = mul i8 %s, 31\n  %s.n = add i8 %m, %x"),
    "offset": (
        ["i8"],
        1,
        LOAD + "  %m = mul i8 %s, 3\n  %y = add i8 %x, %z\n  %s.n = sub i8 %m, %y",
    ),
    "adler": (
        ["i8", "i8"],
        1,
        LOAD + "  %s.n = add i8 %s, %x\n  %t.n = add i8 %t, %s.n",
    ),
    "widen": (
        ["i16"],
        1,
        LOAD
        + "  %w = zext i8 %x to i16\n  %m = mul i16 %s, 31\n  %s.n = add i16 %m, %w",
    ),
    "wal": (
        ["i8", "i8"],
        2,
        """  %j = shl nuw i64 %i, 1
  %p = getelementptr inbounds i8, ptr %a, i64 %j
  %x = load i8, ptr %p, align 1
  %o = getelementptr inbounds i8, ptr %p, i64 1
  %y = load i8, ptr %o, align 1
  %u = add i8 %x, %t
  %s.n = add i8 %s, %u
  %v = add i8 %y, %s.n
  %t.n = add i8 %t, %v""",
    ),
    "sum": (["i8"], 1, LOAD + "  %s.n = add i8 %s, %x\n" + STORE.format("%s.n")),
    "power": (
        ["i8"],
        1,
        LOAD + "  %m = mul i8 %s, 3\n  %s.n = add i8 %m, %x\n" + STORE.format("%s.n"),
    ),
    "late": (["i8"], 1, LOAD + STORE.format("%s") + "  %s.n = add i8 %s, %x"),
    "first": (["i8"], 1, STORE.format("%s") + LOAD + "  %s.n = add i8 %s, %x"),
    # Two bytes at any address, so a store can lie half an element below a load
    "bytes": (
        ["i16"],
        1,
        """  %q = getelementptr inbounds i16, ptr %b, i64 %i
  store i16 %s, ptr %q, align 1
  %p = getelementptr inbounds i16, ptr %a, i64 %i
  %x = load i16, ptr %p, align 1
  %s.n = add i16 %s, %x""",
    ),
    "closed": (
        ["i8"],
        0,
        "  %m = mul i8 %s, 5\n  %s.n = add i8 %m, 3\n" + STORE.format("%s.n"),
    ),
}
STORES = ("sum", "power", "late", "first", "bytes", "closed")

# Term and trips. Each edit is one line of the transformed loop.
DEFECTS = {
    "weight": ("horner", 4),
    "start": ("adler", 4),
    "window": ("sum", 4),
    "late-lane": ("late", 4),
    "overlap": ("sum", 5),
    "order": ("first", 4),
    "wrap": ("bytes", 4),
    "poison": ("wal", 4),
}


def edit(name, ir):
    lines, done = ir.splitlines(), 0
    for i, line in enumerate(lines):
        new = line
        if name == "weight" and "mul <4 x i8>" in line and "<i8" in line:
            # The weights of 31^3, 31^2, 31 and 1. The first becomes one more.
            head, first = re.match(r"(.*<i8 )(-?\d+)", line).groups()
            new = f"{head}{int(first) + 1}{line[len(head) + len(first) :]}"
        elif name == "start" and re.search(r"mul i8 %linrec\.s\S*, 4$", line):
            new = line[:-1] + "3"
        elif name == "window" and "<i32 4, i32 5, i32 0, i32 1>" in line:
            new = line.replace(
                "<i32 4, i32 5, i32 0, i32 1>", "<i32 4, i32 0, i32 1, i32 2>"
            )
        elif name == "late-lane" and "<i32 0, i32 4, i32 5, i32 6>" in line:
            new = line.replace(
                "<i32 0, i32 4, i32 5, i32 6>", "<i32 4, i32 5, i32 6, i32 7>"
            )
        elif name == "overlap" and "icmp uge i64" in line:
            new = re.sub(r"icmp uge i64 .*", "icmp uge i64 4, 1", line)
        elif name == "order" and "icmp ule i64" in line:
            # Forget that the store comes first.
            end = re.search(r"icmp ule i64 (\S+), ", line)[1]
            to = next(
                re.search(r"add i64 (\S+), 1", x)[1]
                for x in lines
                if f"{end} = add" in x
            )
            new = line.replace(f"{end},", f"{to},")
        elif name == "wrap" and (both := re.search(r"and i1 (%\S+), (%\S+)$", line)):
            # Forget that the difference of the addresses wraps.
            new = line.replace(both[2], both[1])
        elif name == "poison" and "= freeze <4 x i8>" in line:
            # The last element has no weight in the first state.
            new = line.replace("freeze <4 x i8>", "shufflevector <4 x i8>")
            old = line.split()[-1]
            new += f", <4 x i8> {old}, <4 x i32> <i32 0, i32 1, i32 2, i32 3>"
        done += new != line
        lines[i] = new
    if done != 1:
        raise SystemExit(f"{name}: edited {done} places\n{ir}")
    return "\n".join(lines) + "\n"


def queries():
    def query(term, trips, where="memory", defect=""):
        return {"term": term, "trips": trips, "elements": where, "defect": defect}

    for name, planted in DEFECTS.items():
        yield query(*planted, defect=name)
    for term in TERMS:
        # One block, a block and a rest, two blocks
        for trips in (2, 3, 4) if term == "wal" else (4, 5, 8):
            yield query(term, trips)
    for term in TERMS:
        if term not in ("closed", "bytes"):
            for trips in (3, 4) if term == "wal" else (5, 8):
                yield query(term, trips, "local")
            for k in (0, 1, 3):
                yield query(term, 2 if term == "wal" else 4, f"undef {k}")


def loop(q):
    types, step, term = TERMS[q["term"]]
    names = ["%s", "%t"][: len(types)]
    n = q["trips"] * step
    args = [f"{t} noundef {v}0" for t, v in zip(types, names)]
    stores = ""
    if q["elements"] != "memory":
        args += [
            f"i8 {'' if q['elements'] == f'undef {i}' else 'noundef '}%x{i}"
            for i in range(n)
        ]
        stores = f"  %a = alloca [{n} x i8], align 1\n"
        for i in range(n):
            stores += f"  %a{i} = getelementptr inbounds i8, ptr %a, i64 {i}\n"
            stores += f"  store i8 %x{i}, ptr %a{i}, align 1\n"
    elif step:
        args.append("ptr noundef %a")
    if q["term"] in STORES:
        args.append("ptr noundef %b")
    if q["term"] == "offset":
        args.append("i8 noundef %z")
    phis = "".join(
        f"  {v} = phi {t} [ {v}0, %entry ], [ {v}.n, %body ]\n"
        for t, v in zip(types, names)
    )
    end = "".join(f"  {v}.r = phi {t} [ {v}.n, %body ]\n" for t, v in zip(types, names))
    if len(types) == 1:
        result = types[0]
        end += f"  ret {result} %s.r\n"
    else:
        result = "{ i8, i8 }"
        end += f"  %r0 = insertvalue {result} poison, i8 %s.r, 0\n"
        end += f"  %r1 = insertvalue {result} %r0, i8 %t.r, 1\n  ret {result} %r1\n"
    return LOOP.format(
        result=result,
        args=", ".join(args),
        stores=stores,
        phis=phis,
        term=term.rstrip("\n"),
        trips=q["trips"],
        end=end,
    )


def flat(ir, trips):
    """Straight-line code, or that and the original loop as the rest.

    The rest must enter at constants below `trips`. Alive2 unrolls `trips` + 1
    times, so no iteration is left out.
    """
    ir = opt(ir, FLATTEN)
    labels = re.findall(r"^([\w.]+):", ir, re.MULTILINE)
    jumps = re.findall(r"^([\w.]+):|label %([\w.]+)", ir, re.MULTILINE)
    here, loops = labels[0], set()
    for label, to in jumps:
        here = label or here
        if to and labels.index(to) <= labels.index(here):
            loops.add((here, to))
    if loops:
        phis = dict(re.findall(r"(%\S+) = phi i64 (.*)", ir))
        start = [
            v for v, _ in re.findall(r"\[ (\S+), (%\S+) \]", phis.get("%i", ""))
            if v != "%next"
        ]  # fmt: skip
        entry = [v for v in start if v.isdigit()]
        for v in start:
            entry += re.findall(r"\[ (\S+), %\S+ \]", phis.get(v, ""))
        if not (
            loops == {("body", "body")}
            and f"%done = icmp eq i64 %next, {trips}\n" in ir
            and "%next = add nuw i64 %i, 1\n" in ir
            and len(start) == 1
            and entry
            and all(v.isdigit() and int(v) < trips for v in entry)
        ):
            raise SystemExit("an unbounded loop is left:\n" + ir)
    return ir


def pair(q):
    """The flattened source and the flattened output of the pass."""
    source = loop(q)
    out = opt(source, PASSES, f"-load-pass-plugin={PLUGIN}")
    if "linrec.body:" not in out:
        raise SystemExit(f"declined: {q}")
    if q["defect"]:
        out = edit(q["defect"], out)
    return flat(source, q["trips"]), flat(out, q["trips"])


def ask(q, seconds):
    a, b = pair(q)
    n = q["trips"] + 1
    with tempfile.TemporaryDirectory() as d:
        Path(d, "a.ll").write_text(a)
        Path(d, "b.ll").write_text(b)
        begin = time.monotonic()
        run = subprocess.run(
            ["alive-tv", f"--smt-to={seconds * 1000}", f"--src-unroll={n}",
             f"--tgt-unroll={n}", "a.ll", "b.ll"],
            cwd=d, capture_output=True, text=True, preexec_fn=limit, check=False,
        )  # fmt: skip
    text = run.stdout + run.stderr
    answer, why = classify(text)
    if not answer:
        raise SystemExit(f"no verdict: {q}\n{text[-2000:]}")
    spent = round(time.monotonic() - begin, 1)
    return {**q, "answer": answer, "why": why, "seconds": spent}


def verdict(rows):
    want = list(queries())
    if [{k: r[k] for k in q} for r, q in zip(rows, want)] != want or len(rows) != len(
        want
    ):
        raise SystemExit("record does not match the query list")
    for r in rows:
        if r["answer"] != "refuted" if r["defect"] else r["answer"] == "refuted":
            raise SystemExit(f"failed: {r}")
    count = {
        a: sum(r["answer"] == a for r in rows) for a in ("proved", "refuted", "unknown")
    }
    print(", ".join(f"{v} {k}" for k, v in count.items()))


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--seconds", type=int, default=600)
    p.add_argument("--jobs", type=int, default=6)
    p.add_argument("--write", type=Path)
    p.add_argument("--read", type=Path)
    p.add_argument("--list", action="store_true")
    a = p.parse_args()
    if a.list:
        for q in queries():
            pair(q)
            print(json.dumps(q))
        return
    if a.read:
        rows = [json.loads(line) for line in a.read.read_text().splitlines()]
    else:
        rows = []
        out = a.write.open("w") if a.write else None
        with ThreadPoolExecutor(a.jobs) as pool:
            for r in pool.map(lambda q: ask(q, a.seconds), queries()):
                print(json.dumps(r), flush=True)
                rows.append(r)
                if out:
                    print(json.dumps(r), file=out, flush=True)
    verdict(rows)


if __name__ == "__main__":
    main()
