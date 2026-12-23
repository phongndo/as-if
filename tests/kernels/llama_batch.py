"""Check the kernels and the models of benchmarks/llama_batch: one order for every batch.

kernel   compares attention.h and weights.h with scalar models of their order.
defects  plants an error in the headers, one at a time. The kernel check must fail each time.
grid     compares the logits of one sequence over batch shapes, as words. The clean arms must be
         equal in every shape. Stock must differ in at least one, or the grid shows nothing.
         --save adds the results to a record that benchmarks/llama_batch_evidence.py reads.

All need the output of benchmarks/llama_batch/build.sh, by default build/llama-batch. The kernel
check does not cover the changes outside the headers (one_order.patch). The grid does.
"""

import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HEADERS = ROOT / "benchmarks/llama_batch"
NAMES = ("one_order.h", "attention.h", "weights.h", "weights_repack.h")
HARNESS = Path(__file__).with_suffix(".cpp")
# GCC may fuse intrinsics that Clang keeps apart, so both have to give the words of the model.
COMPILERS = ("g++", "clang++")
# Name, file, text and replacement
DEFECTS = (
    ("tiles in reverse order", "attention.h", "for (int j = 0; j < shown; j++)", "for (int j = shown - 1; j >= 0; j--)"),
    ("lanes summed one after another", "attention.h", "{ 0, 2 }, { 1, 3 }", "{ 0, 1 }, { 2, 3 }"),
    ("another lane order in the dot kernel", "attention.h", "lo64(t[2 * i], t[2 * i + 1]), hi64(t[2 * i], t[2 * i + 1])",
     "lo64(t[2 * i], t[2 * i + 1]), hi64(t[2 * i + 1], t[2 * i])"),
    ("small weights cut instead of rounded", "attention.h", "_mm512_cvtps_epi64(_mm512_castps512_ps256(g))", "_mm512_cvttps_epi64(_mm512_castps512_ps256(g))"),
    ("a total in slightly larger units", "attention.h", "_mm512_set1_ps(0x1p40f)", "_mm512_set1_ps(0x1.000002p40f)"),
    ("a zero keeps its sign", "attention.h", "_mm512_add_ps(_mm512_loadu_ps(sum + d), _mm512_setzero_ps())", "_mm512_loadu_ps(sum + d)"),
    ("holes are seen", "attention.h", "const __mmask16 off = h | ", "const __mmask16 off = "),
    ("padding is seen", "attention.h", "const bool holes = list || (t + 1) * TILE > p.cells;", "const bool holes = list;"),
    ("a work buffer that is too small", "attention.h", "most * (row + p.dv + 1)", "most * (row + 1)"),
    ("a product rounded twice", "weights.h",
     "sum[c] = _mm512_fmadd_ps(_mm512_cvtepi32_ps(dot[c]), _mm512_mul_ps(s, _mm512_set1_ps(scales[c])), sum[c]);",
     "sum[c] = _mm512_add_ps(_mm512_mul_round_ps(_mm512_cvtepi32_ps(dot[c]), _mm512_mul_ps(s, _mm512_set1_ps(scales[c])), 8), sum[c]);"),
    ("eight chains in another order", "weights.h", "_mm512_add_ps(a[4], a[0]), _mm512_add_ps(a[6], a[2])", "_mm512_add_ps(a[0], a[2]), _mm512_add_ps(a[4], a[6])"),
    ("high bits of the minima", "weights.h", "_mm512_srli_epi16(c, 2), four_high", "_mm512_srli_epi16(c, 4), four_high"),
    # Taking the last of two equal magnitudes in quantize_q8_k is no defect, and no check can catch it. It can only
    # flip the sign of `first`, so the codes, their sums and the scale `d` change sign together. Every integer dot is
    # linear in the codes, and fma(-dot, -scale, sum) = fma(dot, scale, sum). A dot of zero adds a zero to a sum that
    # is never -0: it starts at +0, and it is a multiple of 2^-149, so no step rounds a negative number to zero.
    ("columns quantized to 128 steps", "weights.h", "-127.f / first", "-128.f / first"),
    ("a wrong offset of Q6_K", "weights.h", "-32 * (int32_t) x", "-31 * (int32_t) x"),
    ("codes of -128 not repeated", "weights_repack.h", "if (wraps)", "if (false)"),
    ("matrix rows of experts repacked", "weights_repack.h", "ggml_n_dims(t) != 2 || ", ""),
)  # fmt: skip
SHAPES = [
    "one:1:1", "one:1:16", "one:7:1", "one:7:16", "one:40:1", "one:40:16", "one:64:1", "one:64:16", "one:65:1",
    "one:65:16", "one:512:1", "one:512:16", "one:1:3", "one:1:1:1024", "four:7:16", "four:40:16", "streams:7:16",
    "streams:40:16", "uneven:1:16", "uneven:7:1", "last:7:16", "last:40:16", "cached:1:16", "unified:1:16",
    "unified:512:16", "refilled:7:16", "refilled:40:16",
]  # fmt: skip
# For larger models. The reference is the fastest shape.
FEW = [
    "one:512:16", "one:1:16", "one:1:3", "one:7:16", "one:40:8", "one:64:16", "one:65:16", "four:40:16",
    "streams:40:16", "uneven:7:16", "last:40:16", "cached:1:16", "unified:1:16", "refilled:7:16", "refilled:40:16",
]  # fmt: skip
CLEAN = {
    "one-order": {"GGML_CPU_ONE_ORDER": "1"},
    "minimal": {"GGML_CPU_TILED_MM": "0"},
}


def kernel(built, a, compiler, change=None):
    """Build and run the harness. Return whether it passed."""
    tree = built / "llama/ggml"
    # The libraries were built by GCC and call its OpenMP. The harness has its own threads.
    gomp = Path(
        subprocess.check_output(
            ["g++", "-print-file-name=libgomp.so"], text=True
        ).strip()
    )
    with tempfile.TemporaryDirectory(dir=built) as t:
        Path(t, "one-order").mkdir()
        for name in NAMES:
            text = (HEADERS / name).read_text()
            if change and change[1] == name:
                text = text.replace(change[2], change[3])
            Path(t, "one-order", name).write_text(text)
        subprocess.run(
            [compiler, "-std=c++20", "-O2", "-march=native", "-Wall", "-Wno-unused-function", "-Wno-unused-variable",
             "-Wno-ignored-attributes", "-ffp-contract=fast", "-DGGML_USE_CPU_REPACK", f"-I{t}", *(f"-I{tree / p}" for p in ("include", "src", "src/ggml-cpu")),
             HARNESS, "-o", f"{t}/test", *built.glob("tree/ggml/src/libggml-cpu.a"), *built.glob("tree/ggml/src/libggml-base.a"),
             gomp, f"-Wl,-rpath,{gomp.parent}", "-lpthread", "-lm", "-ldl"],
            check=True, env={k: v for k, v in os.environ.items() if k != "NIX_ENFORCE_NO_NATIVE"},
        )  # fmt: skip
        ok = True
        for arguments in [
            *([] if change else [["exp"]]),
            *([str(seed), str(a.trials), str(a.threads)] for seed in range(a.seeds)),
        ]:
            p = subprocess.run(
                [f"{t}/test", *arguments],
                capture_output=True,
                text=True,
                check=False,
                timeout=600,
            )
            out = (
                p.stdout + p.stderr[-1000:]
            ).strip() or f"no output, exit code {p.returncode}"
            print("  " + out.replace("\n", "\n  "), flush=True)
            ok &= p.returncode == 0
            if not ok:
                break
    return ok


def defects(built, a):
    for change in DEFECTS:
        name, file, old, _ = change
        if (HEADERS / file).read_text().count(old) != 1:
            raise ValueError(f"{name}: not one place in {file}")
        print(name)
        if kernel(built, a, COMPILERS[0], change):
            raise ValueError(f"not caught: {name}")
    print(f"{len(DEFECTS)} planted defects caught")


def grid(program, model, positions, shapes, env):
    """One record per shape. The first shape is the reference."""
    p = subprocess.run(
        [program, "grid", model, str(positions), *shapes],
        env=os.environ | env, capture_output=True, text=True, check=False,
    )  # fmt: skip
    if p.returncode:
        raise ValueError(f"{program} {model}: {p.stderr.strip()[-500:]}")
    return [json.loads(line) for line in p.stdout.splitlines()][1:]


def sha256(path):
    with open(path, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def save(path, built, arm, model, positions, shapes, rows):
    """Add one arm of one model to the record. All arms of a record come from one build."""
    record = (
        json.loads(path.read_text())
        if path.exists()
        else {"programs": {}, "models": {}}
    )
    program = sha256(built / arm / "model")
    if record["programs"].setdefault(arm, program) != program:
        raise ValueError(f"{path} belongs to another build")
    entry = record["models"].setdefault(
        Path(model).name, {"sha256": sha256(model), "arms": {}}
    )
    entry["arms"][arm] = {
        "positions": positions,
        "reference": shapes[0],
        "shapes": rows,
    }
    path.write_text(json.dumps(record, indent=1) + "\n")


def grids(built, a):
    shapes = a.shapes or (FEW if a.few else SHAPES)
    failed = []
    for model in a.models:
        changed = {}
        for arm in a.arms:
            rows = grid(
                built / arm / "model", model, a.positions, shapes, CLEAN.get(arm, {})
            )
            if a.save:
                save(a.save, built, arm, model, a.positions, shapes, rows)
            bad = changed[arm] = [r for r in rows if r["differ"]]
            print(
                f"{Path(model).stem} {arm}: {len(bad)} of {len(rows)} shapes change words",
                flush=True,
            )
            for r in bad:
                print(f"  {r['shape']:16} {r['differ']:12,} of {r['words']:,} words from position {r['first']}, "
                      f"largest gap {r['gap']:.3g}, {r['choices']} other choices")  # fmt: skip
            if arm in CLEAN and bad:
                failed.append(f"{arm} is not clean for {model}")
        if "stock" in changed and not changed["stock"]:
            failed.append(f"the grid finds nothing in stock for {model}")
    if failed:
        raise SystemExit("; ".join(failed))


def main():
    p = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    p.add_argument("suite", choices=("kernel", "defects", "grid"))
    p.add_argument("--built", type=Path, default=ROOT / "build/llama-batch")
    p.add_argument(
        "--trials",
        type=int,
        default=150,
        help="attention shapes per seed, and four times as many products",
    )
    p.add_argument("--seeds", type=int, default=4)
    p.add_argument("--threads", type=int, default=4)
    p.add_argument("--models", nargs="*", default=[ROOT / ".local/refs/smol-bf16.gguf"])
    p.add_argument("--arms", nargs="*", default=["stock", "one-order"])
    p.add_argument("--positions", type=int, default=640)
    p.add_argument("--few", action="store_true", help="fewer shapes, for larger models")
    p.add_argument("--shapes", nargs="*", help="other shapes, see model.cpp")
    p.add_argument(
        "--save", type=Path, metavar="JSON", help="add the results to this record"
    )
    a = p.parse_args()
    if a.suite == "grid":
        grids(a.built, a)
    elif a.suite == "defects":
        defects(a.built, a)
    else:
        for compiler in COMPILERS:
            print(compiler)
            if not kernel(a.built, a, compiler):
                raise SystemExit("words differ")


if __name__ == "__main__":
    sys.exit(main())
