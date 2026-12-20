#!/usr/bin/env python3
"""Generate self-contained 1-click Google AI Ultra Colab notebooks for NVIDIA H100 & TPU v6e.

Embeds the exact locally pre-validated sources (`kernels/cuda/asif_cuda_math.h`,
`kernels/cuda/asif_h100.cu`, `kernels/tpu/asif_tpu_v6e.py`) directly into notebook
cells so zero external repository credentials or manual setup are required.
"""

from __future__ import annotations

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def md_cell(text: str) -> dict:
    return {
        "cell_type": "markdown",
        "metadata": {},
        "source": [line + "\n" for line in text.strip().splitlines()],
    }


def code_cell(code: str) -> dict:
    return {
        "cell_type": "code",
        "execution_count": None,
        "metadata": {},
        "outputs": [],
        "source": [line + "\n" for line in code.strip("\n").splitlines()],
    }


def make_notebook(cells: list[dict], accelerator: str) -> dict:
    return {
        "nbformat": 4,
        "nbformat_minor": 5,
        "metadata": {
            "kernelspec": {
                "display_name": "Python 3",
                "language": "python",
                "name": "python3",
            },
            "language_info": {"name": "python", "version": "3.11"},
            "colab": {
                "provenance": [],
                "gpuType": "H100" if accelerator == "GPU" else None,
            },
            "accelerator": accelerator,
        },
        "cells": cells,
    }


def build_h100_notebook() -> dict:
    cuda_math = (ROOT / "kernels/cuda/asif_cuda_math.h").read_text()
    cuda_main = (ROOT / "kernels/cuda/asif_h100.cu").read_text()

    cells = [
        md_cell(
            """# `as-if` — NVIDIA H100 (SM_90) Bit-Exact Verification & Benchmark Suite

100% self-contained verification notebook targeting Google AI Ultra Colab **NVIDIA H100** (also auto-detects A100/L4/T4).

Verifies **0 bit differences** against saved hashes from **AMD Zen 5 AVX-512**, **AMD RDNA 2 Vulkan GPU**, **Apple M5 Pro ARM64 `SDOT`**, and **Apple M5 Pro Metal 4 GPU**:
- `BF16` RNE (including subnormal `0x00010000 -> 0x0001`)
- Exact binary32 `hypot(x, y) < r` (Pythagorean ties, subnormals, `±Inf`, `NaN`)
- Pure-FP32 TwoProd+Halley 0-ULP `cbrtf`
- Power-of-Two Online Softmax (`5c53b4e5dc8cbbfc`)
- 8-Stage Llama-3 Transformer Layer (`8c988058286cebd9`, `85e17018a97439a4`, `f1b188410e6452ba`, `tok=225`)
- 32-Step Autoregressive RoPE + Live KV-Cache Decode (`4050217ca0ebf835`, `6e41335a2ea4611c`, `868c1ccd8f8dcd32`, `76f5bb48cd7f2ddd`)
- Automatic `cuobjdump --dump-sass` audit + PyTorch / cuBLAS paired-block benchmarks + JSON evidence export."""
        ),
        code_cell(
            """!nvidia-smi --query-gpu=name,compute_cap,memory.total,driver_version --format=csv
!nvcc --version"""
        ),
        code_cell("%%writefile asif_cuda_math.h\n" + cuda_math),
        code_cell("%%writefile asif_h100.cu\n" + cuda_main),
        code_cell(
            """import subprocess

cap = subprocess.check_output(
    ["nvidia-smi", "--query-gpu=compute_cap", "--format=csv,noheader"]
).decode().strip().splitlines()[0].replace(".", "")
arch = f"sm_{cap}"
print(f"Detected GPU compute capability -> compiling with -arch={arch}")

cmd = [
    "nvcc", "-O3", f"-arch={arch}",
    "--fmad=false", "--prec-div=true", "--prec-sqrt=true",
    "asif_h100.cu", "-o", "asif_h100",
]
print("Running:", " ".join(cmd))
subprocess.run(cmd, check=True)

out = subprocess.check_output(["./asif_h100"]).decode()
print(out)
assert "ALL PASS" in out, "Bit-exact verification failed!"
"""
        ),
        code_cell(
            """# Automatic SASS / PTX audit via cuobjdump
import subprocess

sass = subprocess.check_output(["cuobjdump", "--dump-sass", "asif_h100"]).decode()
ptx = subprocess.check_output(["cuobjdump", "--dump-ptx", "asif_h100"]).decode()
with open("asif_h100.sass", "w") as f:
    f.write(sass)

approx_hits = [ln for ln in ptx.splitlines() if any(tok in ln for tok in ("rcp.approx", "rsqrt.approx", "div.approx", "sqrt.approx"))]
print(f"SASS lines: {len(sass.splitlines())}, PTX lines: {len(ptx.splitlines())}, approx_ptx_hits: {len(approx_hits)}")
for ln in sass.splitlines()[:40]:
    print(ln)
"""
        ),
        code_cell(
            """# Paired-block benchmark vs PyTorch (CUDA) + JSON evidence export
import json
import time

import torch  # ty: ignore[import-not-found]

device = torch.device("cuda")
torch.backends.cuda.matmul.allow_tf32 = False
N = 2048
B = 64
x = torch.randn(B, N, device=device, dtype=torch.float32)

# Warmup
for _ in range(20):
    _ = torch.nn.functional.softmax(x, dim=-1)
torch.cuda.synchronize()

t0 = time.perf_counter()
for _ in range(200):
    y_pt = torch.nn.functional.softmax(x, dim=-1)
torch.cuda.synchronize()
us_pt_sm = (time.perf_counter() - t0) * 1e6 / 200.0

# Check batch invariance of PyTorch matmul (B=1 vs B=64)
W = torch.randn(576, 576, device=device, dtype=torch.float32)
X64 = torch.randn(64, 576, device=device, dtype=torch.float32)
y1 = X64[:1] @ W
y64 = (X64 @ W)[:1]
pt_matmul_diffs = int((y1.view(torch.int32) != y64.view(torch.int32)).sum().item())

evidence = {
    "gpu": torch.cuda.get_device_name(0),
    "cuda_version": torch.version.cuda,
    "suite_output": out,
    "approx_ptx_hits": len(approx_hits),
    "pytorch_softmax_64x2048_us": round(us_pt_sm, 2),
    "pytorch_cublas_b1_vs_b64_bit_diffs": pt_matmul_diffs,
}
with open("asif_h100_evidence.json", "w") as f:
    json.dump(evidence, f, indent=2)
print(json.dumps({k: v for k, v in evidence.items() if k != "suite_output"}, indent=2))
print("Saved asif_h100_evidence.json and asif_h100.sass!")
"""
        ),
    ]
    return make_notebook(cells, "GPU")


def build_tpu_notebook() -> dict:
    tpu_py = (ROOT / "kernels/tpu/asif_tpu_v6e.py").read_text()
    cells = [
        md_cell(
            """# `as-if` — Google Cloud TPU v6e (Trillium) JAX/Pallas Bit-Exact Suite

100% self-contained verification notebook targeting Google AI Ultra Colab **TPU v6e** (also works on TPU v5e / v2-8 / CPU).

Verifies **0 bit differences** against saved hashes from **AMD Zen 5 AVX-512**, **AMD RDNA 2 Vulkan GPU**, **Apple M5 Pro ARM64 `SDOT`**, and **Apple M5 Pro Metal 4 GPU**:
- `BF16` RNE (including subnormal `0x00010000 -> 0x0001`)
- Power-of-Two Online Softmax (`5c53b4e5dc8cbbfc`, 0/2048 diffs)
- 32-Lane Canonical RMSNorm (`D=576`)
- Paired-block benchmark vs `jax.nn.softmax` + exact bit-diff count + JSON evidence export."""
        ),
        code_cell(
            """import jax  # ty: ignore[import-not-found]

print("JAX version:", jax.__version__)
print("Backend:", jax.default_backend())
print("Devices:", jax.devices())"""
        ),
        code_cell("%%writefile asif_tpu_v6e.py\n" + tpu_py),
        code_cell(
            """!python3 asif_tpu_v6e.py --json asif_tpu_v6e_evidence.json
!cat asif_tpu_v6e_evidence.json"""
        ),
        code_cell(
            """# Check batch invariance of default TPU MXU matmul (B=1 vs B=64)
import jax  # ty: ignore[import-not-found]
import jax.numpy as jnp  # ty: ignore[import-not-found]
import numpy as np  # ty: ignore[import-not-found]

key = jax.random.PRNGKey(42)
W = jax.random.normal(key, (576, 576), dtype=jnp.float32)
X = jax.random.normal(jax.random.PRNGKey(99), (64, 576), dtype=jnp.float32)
y1_def = (X[:1] @ W).block_until_ready()
y64_def = (X @ W)[:1].block_until_ready()
diffs_def = int(np.sum(np.asarray(y1_def).view(np.uint32) != np.asarray(y64_def).view(np.uint32)))

y1_hi = jnp.matmul(X[:1], W, precision=jax.lax.Precision.HIGHEST).block_until_ready()
y64_hi = jnp.matmul(X, W, precision=jax.lax.Precision.HIGHEST)[:1].block_until_ready()
diffs_hi = int(np.sum(np.asarray(y1_hi).view(np.uint32) != np.asarray(y64_hi).view(np.uint32)))
print(f"TPU matmul B=1 vs B=64 bit diffs: default(bf16 MXU)={diffs_def}/576 | HIGHEST={diffs_hi}/576")"""
        ),
    ]
    return make_notebook(cells, "TPU")


def main() -> int:
    colab_dir = ROOT / "colab"
    colab_dir.mkdir(exist_ok=True)
    h100_path = colab_dir / "nvidia_h100_suite.ipynb"
    tpu_path = colab_dir / "tpu_v6e_suite.ipynb"
    h100_path.write_text(json.dumps(build_h100_notebook(), indent=2) + "\n")
    tpu_path.write_text(json.dumps(build_tpu_notebook(), indent=2) + "\n")
    print(f"Generated {h100_path.relative_to(ROOT)} ({h100_path.stat().st_size} bytes)")
    print(f"Generated {tpu_path.relative_to(ROOT)} ({tpu_path.stat().st_size} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
