# Cloud Accelerator Suites: NVIDIA H100 (CUDA/PTX) & Google TPU v6e (JAX/Pallas)

## Evidence Tier (Honest Classification)

- **Locally Pre-Validated (NOT yet executed on physical cloud H100 or Cloud TPU v6e)**:
  1. **Hopper `sm_90` NVPTX Codegen (`make cuda-ptx-check`)**: `kernels/cuda/asif_cuda_math.h` and `kernels/cuda/asif_h100_ptx_probe.c` compile cleanly under LLVM 23 (`clang -D__NVPTX__ -O3 -fno-fast-math -ffp-contract=off -S -emit-llvm` → `llc -mtriple=nvptx64-nvidia-cuda -mcpu=sm_90 -fp-contract=off`) with **119 exact `div.rn.f32`/`fma.rn.f32`/`add.rn.f32`/`mul.rn.f32` instructions** and **0 approximate `rcp.approx`/`rsqrt.approx`/`div.approx`/`sqrt.approx` leaks**.
  2. **TPU v6e Stdlib IEEE-754 Dry-Run (`make tpu-dryrun`)**: `kernels/tpu/asif_tpu_v6e.py --dry-run-stdlib` executes locally on `z` with zero external packages and verifies `BF16` RNE (`0x00010000 -> 0x0001`), exact `hypot(x, y) < r`, and `OnlineSoftmax(2048)` matching the exact 4-silicon canonical hash **`5c53b4e5dc8cbbfc`** (`0 / 2,048` bit diffs).
  3. **Colab Notebook Integrity (`make colab-check`)**: Both `colab/nvidia_h100_suite.ipynb` and `colab/tpu_v6e_suite.ipynb` are deterministically generated from the tested kernel files via `tools/gen_colab_notebooks.py` and validated as strict `nbformat 4.5` JSON.

## 1-Click Google AI Ultra Colab Artifacts

- **NVIDIA H100 (`colab/nvidia_h100_suite.ipynb` + `kernels/cuda/asif_h100.cu`)**:
  - Compiles with `nvcc -O3 -arch=sm_90 --fmad=false --prec-div=true --prec-sqrt=true` (auto-detecting GPU compute capability).
  - Verifies bit-for-bit match against saved Zen 5 / RDNA 2 / Apple M5 Pro hashes (`bf16`, `hypot_lt`, pure-FP32 0-ULP `cbrtf`, `OnlineSoftmax 5c53b4e5dc8cbbfc`, 8-stage `TransformerLayer 8c988058286cebd9 / 85e17018a97439a4 / f1b188410e6452ba / tok=225`, 32-step `Autoreg 4050217ca0ebf835 / 6e41335a2ea4611c / 868c1ccd8f8dcd32 / 76f5bb48cd7f2ddd`).
  - Automatically captures `cuobjdump --dump-sass` & `cuobjdump --dump-ptx`, audits zero approx PTX leaks, benchmarks against PyTorch/cuBLAS (measuring `B=1` vs `B=64` cuBLAS bit diffs), and exports `asif_h100_evidence.json`.
- **Google TPU v6e (`colab/tpu_v6e_suite.ipynb` + `kernels/tpu/asif_tpu_v6e.py`)**:
  - Enforces `jax_default_matmul_precision="highest"` and exact IEEE-754 `lax.mul`/`lax.add`/`lax.div`/`lax.sqrt`/`lax.bitcast_convert_type`.
  - Verifies `BF16` RNE, `OnlineSoftmax(2048) = 5c53b4e5dc8cbbfc`, and `RMSNorm32(576)`, benchmarks against `jax.nn.softmax` (recording exact bit-diff counts) and TPU default MXU vs `Precision.HIGHEST` `B=1` vs `B=64` matmul drift, and exports `asif_tpu_v6e_evidence.json`.
