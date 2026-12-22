"""Ask Alive2 whether whole loops from ExactReduce refine their source.

The pass runs with its small parameters, so unrolling covers the vector path,
a refused chunk, the resumed loop and the start test. Loads may return poison.
Every planted defect must be refuted. A timeout is unknown, not a pass.
Run inside `nix develop .#alive` after `make build/ExactReduce.so`.
"""

import argparse
import json
import resource
import subprocess
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

PLUGIN = Path("build/ExactReduce.so").resolve()
PASSES = "loop-simplify,lcssa,as-if-exact-reduce-small"

LOOP = """define half @f(ptr %a, half {undef}%s0, i64 noundef %n) {{
entry:
  %some = icmp ne i64 %n, 0
  call void @llvm.assume(i1 %some)
  %few = icmp ule i64 %n, {most}
  call void @llvm.assume(i1 %few)
  br label %body
body:
  %i = phi i64 [ 0, %entry ], [ %next, %body ]
  %s = phi half [ {start}, %entry ], [ %sum, %body ]
  %p = getelementptr inbounds i16, ptr %a, i64 %i
  %w = load i16, ptr %p, align 2
{term}
  %next = add nuw i64 %i, 1
  %done = icmp eq i64 %next, %n
  br i1 %done, label %exit, label %body
exit:
  %r = phi half [ %sum, %body ]
  ret half %r
}}
declare void @llvm.assume(i1)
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

DEFECTS = {
    "late-bound": "unsigned",
    "early-bound": "signed",
    "start-sign": "negated",
    "freeze": "unsigned",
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
    for undef in ("noundef ", ""):
        for term in TERMS:
            yield {
                "term": term,
                "start": "%s0",
                "most": 2,
                "undef": undef,
                "defect": "",
            }
    for term in ("unsigned", "signed", "count"):
        yield {
            "term": term,
            "start": "0.0",
            "most": 4,
            "undef": "noundef ",
            "defect": "",
        }
    for name, term in DEFECTS.items():
        yield {
            "term": term,
            "start": "%s0",
            "most": 2,
            "undef": "noundef ",
            "defect": name,
        }


def limit():
    resource.setrlimit(resource.RLIMIT_AS, (6 << 30, 6 << 30))


def ask(q, seconds):
    source = LOOP.format(**{**q, "term": TERMS[q["term"]]})
    with tempfile.TemporaryDirectory() as d:
        a, b = Path(d, "a.ll"), Path(d, "b.ll")
        a.write_text(source)
        out = subprocess.run(
            ["opt", f"-load-pass-plugin={PLUGIN}", f"-passes={PASSES}", "-S", a],
            capture_output=True,
            text=True,
            check=True,
        ).stdout
        if "exact.chunk:" not in out:
            raise SystemExit(f"declined: {q}")
        b.write_text(edit(q["defect"], out) if q["defect"] else out)
        n = q["most"] + 1
        begin = time.monotonic()
        run = subprocess.run(
            [
                "alive-tv",
                f"--smt-to={seconds * 1000}",
                f"--src-unroll={n}",
                f"--tgt-unroll={n}",
                a,
                b,
            ],
            capture_output=True,
            text=True,
            preexec_fn=limit,
            check=False,
        )
    text = run.stdout + run.stderr
    if "Transformation seems to be correct" in text:
        answer = "proved"
    elif "Transformation doesn't verify" in text:
        answer = "refuted"
    else:
        answer = "unknown"
    return {**q, "answer": answer, "seconds": round(time.monotonic() - begin, 1)}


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
    a = p.parse_args()
    if a.read:
        rows = [json.loads(line) for line in a.read.read_text().splitlines()]
    else:
        with ThreadPoolExecutor(a.jobs) as pool:
            rows = []
            for r in pool.map(lambda q: ask(q, a.seconds), queries()):
                print(json.dumps(r), flush=True)
                rows.append(r)
        if a.write:
            a.write.write_text("".join(json.dumps(r) + "\n" for r in rows))
    verdict(rows)


if __name__ == "__main__":
    main()
