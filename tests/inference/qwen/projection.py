"""Private T4 runner for staged Q4_0 traces and a BF16 output projection.

Use bundle.py so the source set is explicit. No Colab account operations
are performed here. Only the pinned public output shard is fetched.
"""

import argparse
import subprocess
import sys
import time
from pathlib import Path

import checkpoint
import head_cases
from t4 import build, export, identify

MODEL = "dd00ccd6925c4ef847a70857c4c6f1aa9d52bd0ab726dafa26876cc4a4aa3307"
FRAME = "7d293fd0794aa39ef340e36c6468ac39dfd1c0b340cb45d009a4db7e2f7fcea9"
SHARD = "model-00005-of-00005.safetensors"


def smol(dest, model):
    checkpoint.check_file(model, 77575872, MODEL)
    print("weights", MODEL)
    build(dest, "asif_smol_cuda.cu", "smol")
    args = ["./smol", model, "--traces", "serial", "batched"]
    run = subprocess.run(args, check=False, timeout=90)
    for label in ("serial", "batched"):
        path = Path(label)
        if path.is_file():
            export(dest, label, path.read_bytes())
    run.check_returncode()


def head(base, frame, dest, host):
    checkpoint.check_file(frame, 131092, FRAME)
    print("frame", FRAME)
    if host:
        exe = host
    else:
        build(dest, "head.cu", "project")
        exe = str(Path("project").resolve())
    folder = Path.cwd()
    path, fixture, _, queries = head_cases.fixture(folder)
    target = folder / "projection.bin"
    head_cases.controls(folder, exe, path, fixture)
    head_cases.execute(exe, path, fixture, target, head_cases.CASES, [len(queries)])
    head_cases.lanes(folder, exe)
    head_cases.large_tie(folder, exe)
    for attempt in range(2):
        try:
            root = checkpoint.prepare("8B", base, not host, only=SHARD)
            break
        except (RuntimeError, OSError) as e:
            print("shard attempt", attempt + 1, type(e).__name__, flush=True)
            if attempt or host:
                raise RuntimeError("could not fetch pinned output shard") from None
    ((name, spec),) = checkpoint.header(root / SHARD)
    if name != "lm_head.weight" or spec.shape != (151936, 4096) or spec.start != 128:
        raise ValueError("unexpected output shard")
    head_cases.execute(
        exe, spec.path, frame, target, head_cases.REAL, [16] if host else [1, 16]
    )
    if not host:
        export(dest, "times", Path("projection.csv").read_bytes())
        for n in (1, 4, 8, 16):
            export(dest, "fp" + str(n), Path(f"sgemm-{n}.bin").read_bytes())
    export(dest, "values", target.read_bytes())


def main():
    p = argparse.ArgumentParser()
    p.add_argument("dest", type=Path)
    p.add_argument("--host", type=Path)
    p.add_argument("--base", type=Path, default=Path("."))
    p.add_argument("--part", choices=["all", "head", "smol"], default="all")
    args = p.parse_args()
    if sys.byteorder != "little":
        raise ValueError("little-endian Linux required")
    print("python", sys.version, "mode", args.part)
    dest = args.dest.resolve()
    if not args.host:
        identify()
    failed = []
    if not args.host and args.part != "head":
        start = time.perf_counter()
        try:
            smol(dest, dest / "asif-model.gguf")
        except (RuntimeError, ValueError, OSError, subprocess.SubprocessError) as exc:
            print("failed smol", type(exc).__name__, str(exc))
            failed.append("smol")
        print("smol_s", time.perf_counter() - start)
    if args.part != "smol":
        start = time.perf_counter()
        try:
            head(args.base, dest / "asif-query.bin", dest, args.host)
        except (RuntimeError, ValueError, OSError, subprocess.SubprocessError) as exc:
            print("failed projection", type(exc).__name__, str(exc))
            failed.append("projection")
        print("projection_s", time.perf_counter() - start)
    if failed:
        raise RuntimeError(failed)


if __name__ == "__main__":
    main()
