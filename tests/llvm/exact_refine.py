"""Ask Alive2 whether whole loops from ExactReduce refine their source.

The pass runs with its small parameters: chunks of two and no minimum trip
count. Trip counts and starting values are constants, so stock LLVM passes can
flatten both loops before the query. Three iterations reach a full chunk, a
short one, and a refusal of either. Every planted defect must be refuted. A
timeout is unknown, not a pass.

Alive2 lets the function's memory hold poison but never undef. So some queries
take the elements as arguments, which may be undef, and store them first.
Run inside `nix develop .#alive` after `make build/ExactReduce.so`.
"""

import argparse
import json
import re
import resource
import subprocess
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

PLUGIN = Path("build/ExactReduce.so").resolve()
PASSES = "loop-simplify,lcssa,as-if-exact-reduce-small"

# The chunk loop has a constant trip count only once the loop inside it is gone.
ROUND = "loop-simplify,lcssa,loop(loop-unroll-full),simplifycfg,sroa,"
ROUND += "instcombine<no-verify-fixpoint>,simplifycfg,gvn,adce,simplifycfg"
FLATTEN = f"function({ROUND},{ROUND},{ROUND})"

LOOP = """define half @f({args}) {{
entry:
{stores}  br label %body
body:
  %i = phi i64 [ 0, %entry ], [ %next, %body ]
  %s = phi half [ {start}, %entry ], [ %sum, %body ]
  %p = getelementptr inbounds i16, ptr %a, i64 %i
  %w = load i16, ptr %p, align 2
{term}
  %next = add nuw i64 %i, 1
  %done = icmp eq i64 %next, {trips}
  br i1 %done, label %exit, label %body
exit:
  %r = phi half [ %sum, %body ]
  ret half %r
}}
declare half @llvm.fmuladd.f16(half, half, half)
"""

# The unsigned form is tested after a chunk, the signed form before it.
UNSIGNED = """  %x = and i16 %w, 2047
  %f = uitofp i16 %x to half
  %sum = fadd half %s, %f"""
SIGNED = """  %x = ashr i16 %w, 7
  %f = sitofp i16 %x to half
  %sum = fadd half %s, %f"""
TERMS = {
    "unsigned": UNSIGNED,
    "signed": SIGNED,
    "minus": SIGNED.replace("fadd", "fsub"),
    "negated": SIGNED.replace(
        "  %sum = fadd half %s, %f", "  %g = fneg half %f\n  %sum = fadd half %s, %g"
    ),
    "square": """  %x = ashr i16 %w, 11
  %f = sitofp i16 %x to half
  %q = fmul half %f, %f
  %sum = fadd half %s, %q""",
    "fused": """  %x = ashr i16 %w, 11
  %f = sitofp i16 %x to half
  %sum = call half @llvm.fmuladd.f16(half %f, half %f, half %s)""",
    "count": """  %c = icmp sgt i16 %w, 0
  %t = fadd half %s, 1.0
  %sum = select i1 %c, half %t, half %s""",
}

# Integers, the largest start that still leaves room, a fraction and minus zero.
STARTS = ("3.0", "-7.0", "2040.0", "0.5", "-0.0")
# Term, start, trips and where the elements are. The other terms freeze each
# element, so only the count, whose condition is not frozen, needs the freeze of
# the chunk's sum. Its sum is tested before a chunk, so the fault needs a start
# with room for one chunk and not for two.
DEFECTS = {
    "late-bound": ("unsigned", "0.0", 3, "memory"),
    "early-bound": ("signed", "2040.0", 3, "memory"),
    "start-sign": ("negated", "-0.0", 3, "memory"),
    "freeze": ("count", "2046.0", 3, "argument"),
}


def edit(name, ir):
    """Weaken one test in the transformed loop."""
    lines = ir.splitlines()
    done = 0
    for i, line in enumerate(lines):
        if name == "late-bound" and "icmp sle i64" in line and line.endswith(", 2048"):
            lines[i], done = line.replace(", 2048", ", 4096"), done + 1
        # The signed form admits |S| <= 1536 for terms up to 256 and chunks of 2.
        elif (
            name == "early-bound" and "icmp ule i64" in line and line.endswith(", 3072")
        ):
            lines[i], done = line.replace(", 3072", ", 4096"), done + 1
        elif name == "start-sign" and "icmp eq i16" in line and "bitcast" not in line:
            # Compare values instead of encodings, which admits negative zero.
            left, right = line.split("icmp eq i16 ")[1].split(", ")
            source = {
                part.split(" = ")[0].strip(): part.split("bitcast half ")[1].split(
                    " to"
                )[0]
                for part in lines
                if "bitcast half" in part
            }
            head = line.split("icmp eq")[0]
            lines[i] = f"{head}fcmp oeq half {source[left]}, {source[right]}"
            done += 1
        elif name == "freeze" and "= freeze i32" in line:
            head, value = line.split("freeze i32 ")
            lines[i], done = f"{head}add i32 {value}, 0", done + 1
    if done != 1:
        raise SystemExit(f"{name}: edited {done} places")
    return "\n".join(lines) + "\n"


def queries():
    def query(term, start, trips, where="memory", defect=""):
        return {
            "term": term,
            "start": start,
            "trips": trips,
            "elements": where,
            "defect": defect,
        }

    for name, planted in DEFECTS.items():
        yield query(*planted, name)
    for trips in (2, 3):
        for term in TERMS:
            yield query(term, "0.0", trips)
    for start in STARTS:
        for term in ("unsigned", "signed", "negated"):
            yield query(term, start, 3)
    for term in TERMS:
        yield query(term, "0.0", 2, "argument")
    for start, trips in (("0.0", 3), ("2046.0", 3), ("2046.0", 4)):
        yield query("count", start, trips, "argument")


def loop(q):
    args, stores = "ptr %a", ""
    if q["elements"] == "argument":
        n = q["trips"]
        args = ", ".join(f"i16 %x{i}" for i in range(n))
        stores = f"  %a = alloca [{n} x i16], align 2\n"
        for i in range(n):
            stores += f"  %q{i} = getelementptr inbounds i16, ptr %a, i64 {i}\n"
            stores += f"  store i16 %x{i}, ptr %q{i}, align 2\n"
    return LOOP.format(
        args=args,
        stores=stores,
        start=q["start"],
        trips=q["trips"],
        term=TERMS[q["term"]],
    )


def limit():
    resource.setrlimit(resource.RLIMIT_AS, (6 << 30, 6 << 30))


def opt(ir, passes, *flags):
    run = subprocess.run(
        ["opt", *flags, f"-passes={passes}", "-S", "-"],
        input=ir,
        capture_output=True,
        text=True,
        check=True,
    )
    return run.stdout


def bounded(ir, trips):
    """Is the only loop the original, entered at constants below `trips`?"""
    phis = dict(re.findall(r"(%\S+) = phi i64 (.*)", ir))
    test = re.search(r"%done = icmp eq i64 %next, (\d+)", ir)
    step = re.search(r"%next = add nuw i64 %i, 1\n", ir)
    start = re.fullmatch(
        r"\[ %next, %body \], \[ (\S+), %\S+ \]", phis.get("%i", "").strip()
    )
    if not (test and step and start and int(test[1]) == trips):
        return False
    entry = re.findall(r"\[ (\S+), %\S+ \]", phis.get(start[1], ""))
    return bool(entry) and all(v.isdigit() and int(v) < trips for v in entry)


def flat(ir, trips):
    """Straight-line code, or that and one loop of at most `trips` iterations.

    The loop is the original one that a refused chunk resumes. Alive2 unrolls
    `trips` + 1 times, so no iteration is left out.
    """
    ir = opt(ir, FLATTEN)
    run = subprocess.run(
        ["opt", "-passes=print<loops>", "-disable-output", "-"],
        input=ir,
        capture_output=True,
        text=True,
        check=True,
    )
    loops = run.stderr.count("Loop at depth")
    if loops > 1 or (loops and not bounded(ir, trips)):
        raise SystemExit("an unbounded loop is left:\n" + ir)
    return ir


def pair(q):
    """The flattened source and the flattened output of the pass."""
    source = loop(q)
    out = opt(source, PASSES, f"-load-pass-plugin={PLUGIN}")
    if "exact.chunk:" not in out:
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
            [
                "alive-tv",
                f"--smt-to={seconds * 1000}",
                f"--src-unroll={n}",
                f"--tgt-unroll={n}",
                "a.ll",
                "b.ll",
            ],
            cwd=d,
            capture_output=True,
            text=True,
            preexec_fn=limit,
            check=False,
        )
    answer, why = classify(run.stdout + run.stderr)
    if not answer:
        raise SystemExit(f"no verdict: {q}\n{(run.stdout + run.stderr)[-2000:]}")
    return {
        **q,
        "answer": answer,
        "why": why,
        "seconds": round(time.monotonic() - begin, 1),
    }


def classify(text):
    """The answer, and which limit was reached if there is none."""
    if "Transformation seems to be correct" in text:
        return "proved", ""
    if "Transformation doesn't verify" in text:
        return "refuted", ""
    if "ERROR: Timeout" in text:
        return "unknown", "time"
    if "ERROR: SMT Error" in text and "memout" in text:
        return "unknown", "memory"
    return None, ""


def verdict(rows):
    want = [{k: v for k, v in q.items()} for q in queries()]
    got = [{k: r[k] for k in q} for r, q in zip(rows, want)]
    if got != want or len(rows) != len(want):
        raise SystemExit("record does not match the query list")
    for r in rows:
        bad = r["answer"] != "refuted" if r["defect"] else r["answer"] == "refuted"
        if bad:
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
        with ThreadPoolExecutor(a.jobs) as pool:
            rows = []
            out = a.write.open("w") if a.write else None
            for r in pool.map(lambda q: ask(q, a.seconds), queries()):
                print(json.dumps(r), flush=True)
                rows.append(r)
                if out:
                    print(json.dumps(r), file=out, flush=True)
    verdict(rows)


if __name__ == "__main__":
    main()
