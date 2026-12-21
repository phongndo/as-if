#!/usr/bin/env python3
"""Embed current CUDA and JAX suite sources in offline notebook templates."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def cell(text: str, *, markdown=False) -> dict:
    text = text.strip("\n") + "\n"
    if not markdown and not text.startswith("%%writefile "):
        text = text.rstrip("\n")
        compile(text, "cell", "exec")
    return {
        "id": hashlib.sha256(text.encode()).hexdigest()[:16],
        "cell_type": "markdown" if markdown else "code",
        "metadata": {},
        **({} if markdown else {"execution_count": None, "outputs": []}),
        "source": text.splitlines(keepends=True),
    }


def embed(path: str) -> dict:
    source = ROOT / path
    data = source.read_text()
    if source.suffix == ".py":
        compile(data, path, "exec")
    c = cell(f"%%writefile {source.name}\n" + data)
    if "".join(c["source"][1:]).encode() != source.read_bytes():
        raise ValueError(f"source bytes changed for {path}")
    return c


def notebook(accelerator: str, cells: list[dict]) -> str:
    if len({item["id"] for item in cells}) != len(cells):
        raise ValueError("duplicate cell ID")
    obj = {
        "nbformat": 4,
        "nbformat_minor": 5,
        "metadata": {
            "kernelspec": {
                "display_name": "Python 3",
                "language": "python",
                "name": "python3",
            },
            "language_info": {"name": "python"},
            "accelerator": accelerator,
        },
        "cells": cells,
    }
    return json.dumps(obj, indent=2, ensure_ascii=False) + "\n"


def cuda() -> str:
    return notebook(
        "GPU",
        [
            cell(
                """# CUDA correctness probes

Use an isolated working directory. The next cells write three source files
and build for the GPU reported by the runtime. They check fixed samples and
hashes and inspect generated code. A successful run covers this device and
configuration. A PTX text search alone cannot establish numerical equivalence.
""",
                markdown=True,
            ),
            embed("kernels/cuda/root_check.h"),
            embed("kernels/cuda/asif_cuda_math.h"),
            embed("kernels/cuda/asif_h100.cu"),
            cell(
                """import hashlib
import json
import subprocess
from pathlib import Path


def output(*args):
    return subprocess.check_output(args, text=True)


caps = output("nvidia-smi", "--query-gpu=compute_cap", "--format=csv,noheader")
cap = caps.strip().splitlines()[0].replace(".", "")
if not cap.isdecimal():
    raise ValueError(f"unexpected compute capability {cap!r}")
cmd = [
    "nvcc",
    "-O3",
    f"-gencode=arch=compute_{cap},code=[sm_{cap},compute_{cap}]",
    "--fmad=false",
    "--ftz=false",
    "--prec-div=true",
    "--prec-sqrt=true",
    "asif_h100.cu",
    "-o",
    "asif_h100",
]
report = Path("asif_h100_evidence.json")
report.unlink(missing_ok=True)
print(output("nvcc", "--version"), cmd)
subprocess.run(cmd, check=True)
log = output("./asif_h100", "--json", str(report))
print(log)
result = json.loads(report.read_text())
if result["failures"] != 0 or "ALL PASS" not in log:
    raise ValueError("CUDA checks failed")
if result["sm"].replace(".", "") != cap:
    raise ValueError("compiled for a different device")
sass = output("cuobjdump", "--dump-sass", "asif_h100")
ptx = output("cuobjdump", "--dump-ptx", "asif_h100")
if ".entry" not in ptx or "Function :" not in sass:
    raise ValueError("missing compiled kernel listing")
Path("asif_h100.sass").write_text(sass)
Path("asif_h100.ptx").write_text(ptx)
ops = ("rcp.approx", "rsqrt.approx", "div.approx", "sqrt.approx")
hits = [line for line in ptx.splitlines() if any(op in line for op in ops)]
files = [
    "root_check.h",
    "asif_cuda_math.h",
    "asif_h100.cu",
    "asif_h100",
    "asif_h100.sass",
    "asif_h100.ptx",
]
audit = {
    "command": cmd,
    "nvcc": output("nvcc", "--version"),
    "driver": output(
        "nvidia-smi", "--query-gpu=name,driver_version", "--format=csv,noheader"
    ),
    "sha256": {
        name: hashlib.sha256(Path(name).read_bytes()).hexdigest() for name in files
    },
    "approx_ptx_lines": hits,
    "suite": result,
}
Path("asif_h100_audit.json").write_text(json.dumps(audit, indent=2))
print("PTX lines with approximate operations in any kernel", len(hits))
"""
            ),
            cell(
                """# Optional fixed-shape PyTorch control, separate from CUDA suite results.
import torch  # ty: ignore[import-not-found]

torch.backends.cuda.matmul.allow_tf32 = False
rng = torch.Generator(device="cuda").manual_seed(42)
w = torch.randn(576, 576, generator=rng, device="cuda", dtype=torch.float32)
x = torch.randn(64, 576, generator=rng, device="cuda", dtype=torch.float32)
a = x[:1] @ w
b = (x @ w)[:1]
diffs = int((a.view(torch.int32) != b.view(torch.int32)).sum().item())
print(torch.__version__, torch.version.cuda, torch.cuda.get_device_name(0))
print("first row differences at batch sizes 1 and 64", diffs, "of 576")
"""
            ),
        ],
    )


def tpu() -> str:
    return notebook(
        "TPU",
        [
            cell(
                """# JAX inference and training probes

Run in an isolated directory on the selected JAX device. This embeds the
JAX helper and driver, then checks fixed hashes and reports the backend.
The historical file name does not identify the accelerator used for a run.
""",
                markdown=True,
            ),
            embed("kernels/tpu/binary32_jax.py"),
            embed("kernels/tpu/asif_tpu_v6e.py"),
            cell(
                """import json
import subprocess
import sys
from pathlib import Path

report = Path("asif_tpu_v6e_evidence.json")
report.unlink(missing_ok=True)
subprocess.run([sys.executable, "asif_tpu_v6e.py", "--json", str(report)], check=True)
result = json.loads(report.read_text())
print(result["backend"], result["devices"], result["jax"])
print(result["comparisons"])
"""
            ),
        ],
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail on stale notebooks")
    args = parser.parse_args()
    dest = ROOT / "colab"
    if not args.check:
        dest.mkdir(exist_ok=True)
    for name, content in [
        ("nvidia_h100_suite.ipynb", cuda()),
        ("tpu_v6e_suite.ipynb", tpu()),
    ]:
        path = dest / name
        if args.check:
            if not path.is_file() or path.read_bytes() != content.encode():
                raise SystemExit(
                    f"{name} stale, run python3 tools/gen_colab_notebooks.py"
                )
        else:
            path.write_text(content)
        print(name, hashlib.sha256(content.encode()).hexdigest())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
