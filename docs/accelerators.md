# Cloud Accelerator Suites: NVIDIA CUDA (L4 / T4 / H100) & Google Cloud TPU (v5e / v6e)

## Evidence Tier (Honest Classification)

- **Physical Cloud Silicon Validated (4th Vendor — Google Cloud TPU v5e, `TPU_0`, JAX/XLA)** — archived at `.local/evidence/google_tpu_v5e_evidence.json`:
  - **8 / 8 suites PASS** and **0 bit differences** against AMD Zen 5 AVX-512, AMD RDNA 2 Vulkan GPU, Apple M5 Pro ARM64 `SDOT`, Apple M5 Pro Metal 4 GPU, NVIDIA L4 (`sm_89`), and NVIDIA Tesla T4 (`sm_75`) — completing **7 physical silicons across all 4 major vendors (AMD, Apple, NVIDIA, Google)**!
  - **Real Google TPU v5e VPU Approximation Discovery (65,536 inputs in `[1.0, ~1.0078]`)**:
    - Native XLA `lax.rsqrt(x)`: **`28,779 / 65,536` errors (43.9%)**
    - Native XLA `lax.div(1.0, lax.sqrt(x))`: **`28,779 / 65,536` errors (43.9%)** — XLA lowers `1/sqrt(x)` directly to the TPU's approximate `rsqrt` unit!
    - Native XLA `lax.div(1.0, x)`: **`15,372 / 65,536` errors (23.5%)**
    - Native XLA `lax.sqrt(x)`: **`8,778 / 65,536` errors (13.4%)**
    - **`as-if` EFT `cr_rsqrtf` / `fdiv_cr` / `fsqrt_cr`**: **`0 / 65,536` errors (0.000%)** across all three!
  - **Real Google TPU v5e MXU `B=1` vs `B=64` Matmul Drift (`576×576`)**:
    - `Precision.DEFAULT` (BF16 MXU): **`576 / 576` (100.0%)** outputs drift between `B=1` and `B=64`.
    - `Precision.HIGHEST` (FP32 MXU): **`481 / 576` (83.5%)** outputs still drift between `B=1` and `B=64`!
  - **Real Google TPU v5e Softmax Drift & Timing (`N=2048`)**:
    - `as-if` Power-of-Two Online Softmax: **`5c53b4e5dc8cbbfc`** (`0 / 2,048` diffs vs all 6 other silicons), `975.5 µs` vs `jax.nn.softmax` `158.6 µs` (`6.15×` slower due to sequential 128-tile `lax.scan`, whereas `jax.nn.softmax` drifts on **`1,999 / 2,048` = 97.6%** of outputs).
  - **All 13 TPU v5e Canonical Hashes Verified Bit-Exact (`0` diffs)**: `BF16` (`0x00010000 -> 0x0001`), `OnlineSoftmax(2048) = 5c53b4e5dc8cbbfc`, `RMSNorm32(4096) = 46382772b7ce9e42`, `Q4_0 × Q8_0(1024×4096) = 88f781674f057025`, `8-Stage Transformer(B=16)` (`h=8c988058286cebd9`, `log=85e17018a97439a4`, `allB=f1b188410e6452ba`, `tok=225`), `32-Step Autoreg RoPE+KV` (`tok=4050217ca0ebf835`, `K=6e41335a2ea4611c`, `V=868c1ccd8f8dcd32`, `h=76f5bb48cd7f2ddd`), `MXFP4(1024×1024) = ce3d2d8ef3081efc`, and `16-Step DetAdamW = ae5ca3912830072f`.
- **Physical Cloud Silicon Validated (3rd Vendor — NVIDIA CUDA 13.0, Driver 580.82.07)**:
  1. **NVIDIA L4 (Ada Lovelace `SM 8.9`, 58 SMs, 23 GiB)** — archived at `.local/evidence/nvidia_l4_evidence.json`:
     - **0 / 9 suite failures** and **0 bit differences** against AMD Zen 5 AVX-512, AMD RDNA 2 Vulkan GPU, Apple M5 Pro ARM64 `SDOT`, Apple M5 Pro Metal 4 GPU, and Google Cloud TPU v5e across **all 16 canonical hashes**!
     - **Exhaustive All-$2^{32}$ (`4,294,967,296` inputs) `cbrtf_cr`**: **`0 / 4,294,967,296`** errors (vs NVIDIA CUDA `cbrtf`: **`517,699,732 / 4,294,967,296` = 12.05%** errors!) at **`32.15 Gelem/s`** vs CUDA `cbrtf` **`32.10 Gelem/s`** (**1.002×**, zero overhead for 0-ULP!).
     - **Exhaustive All-$2^{32}$ (`4,294,967,296` inputs) `cr_rsqrtf` (zero FP64/sqrt/div)**: **`0 / 4,294,967,296`** errors (vs NVIDIA CUDA `rsqrtf`: **`463,314,104`** errors = 21.6% of positives; IEEE `1.0f/sqrtf(x)`: **`556,013,448`** double-rounding errors = 25.9%!) at **`32.03 Gelem/s`** (matches `1/sqrtf` `32.03 Gelem/s`, **2.29× faster** than FP64 `14.01 Gelem/s`!).
     - **`cuobjdump` PTX/SASS audit**: `5,408` PTX lines, `12,856` `sm_89` SASS lines, **`0` approximate PTX leaks** (`rcp.approx`, `rsqrt.approx`, `div.approx`, `sqrt.approx`) inside all `as-if` kernels!
     - **Throughput**: `OnlineSoftmax(64×2048) = 54.4 µs` (vs PyTorch `10.9 µs`), `RMSNorm32(64×4096) = 26.2 µs`, `Q4_0 × Q8_0(1024×4096) = 48.0 GMAC/s`, `8-Stage TransformerLayer(B=16) = 40,880 tok/s`, `32-Step Autoreg = 5.50 ms`.
     - **Real PyTorch/cuBLAS `B=1` vs `B=64` Matmul Drift (`576×576`)**: **`482 / 576` (83.7%)** drifted outputs with `allow_tf32=False` (strict FP32 cuBLAS) and **`576 / 576` (100.0%)** drifted outputs with `allow_tf32=True`!
  2. **NVIDIA Tesla T4 (Turing `SM 7.5`, 40 SMs, 15 GiB)** — archived at `.local/evidence/nvidia_t4_evidence.json`:
     - **0 / 9 suite failures**, **0 bit differences** across all 16 canonical hashes, **0 approx PTX leaks** (`12,552` `sm_75` SASS lines).
     - `cbrtf_cr`: **`0 / 4,194,304`** errors (vs CUDA `cbrtf` `388,994 / 4,194,304`) at **`30.52 Gelem/s`** (vs `30.62 Gelem/s`).
     - `cr_rsqrtf`: **`0 / 17,956,864`** errors (all $2^{24}$ mantissas + subnormals + edges; vs CUDA `rsqrtf` `3,869,436`, `1/sqrtf` `4,675,625`) at **`30.12 Gelem/s`** (**4.16× faster** than FP64 `7.24 Gelem/s`).
     - PyTorch/cuBLAS `B=1` vs `B=64` drift: **`509 / 576` (88.4%)** in FP32.
- **Locally Pre-Validated (Awaiting Cloud Capacity — Temporary Unavailable on Colab `H100`, `A100`, `V6E1`)**:
  1. **Hopper `sm_90` NVPTX Codegen (`make cuda-ptx-check`)**: `kernels/cuda/asif_cuda_math.h` and `kernels/cuda/asif_h100_ptx_probe.c` compile cleanly under LLVM 23 (`clang -D__NVPTX__ -O3 -fno-fast-math -ffp-contract=off -S -emit-llvm` → `llc -mtriple=nvptx64-nvidia-cuda -mcpu=sm_90 -fp-contract=off`) with **170+ exact `.rn.f32` instructions** and **0 approximate PTX leaks**.
  2. **TPU Stdlib IEEE-754 Dry-Run (`make tpu-dryrun`)**: `kernels/tpu/asif_tpu_v6e.py --dry-run-stdlib` executes locally on `z` with zero external packages and verifies `BF16` RNE (`0x00010000 -> 0x0001`), exact `hypot(x, y) < r`, `OnlineSoftmax(2048) = 5c53b4e5dc8cbbfc`, `RMSNorm32(4096) = 46382772b7ce9e42`, and `FP8 E4M3 = 488d1106`.
  3. **Colab Notebook Integrity (`make colab-check`)**: Both `colab/nvidia_h100_suite.ipynb` and `colab/tpu_v6e_suite.ipynb` are deterministically generated via `tools/gen_colab_notebooks.py` and pass `ruff format --check` and strict `nbformat 4.5` JSON validation.

## Cross-Silicon Canonical Hash Matrix (7 Physical Silicons Across All 4 Major Vendors)

| Kernel / Suite | Canonical Hash | AMD Zen 5 | AMD RDNA 2 | Apple M5 ARM64 | Apple M5 Metal 4 | NVIDIA L4 (`sm_89`) | NVIDIA T4 (`sm_75`) | Google TPU v5e |
|---|---|---|---|---|---|---|---|---|
| `BF16 RNE` (`0x00010000`) | `0x0001` | PASS | PASS | PASS | PASS | PASS | PASS | **PASS** |
| `cr_rsqrtf` (0-ULP pure-FP32) | `0` err | PASS ($2^{32}$) | PASS | PASS ($2^{32}$) | PASS | **PASS ($2^{32}$)** | PASS ($2^{24}$+) | **PASS (65,536)** |
| `cbrtf_cr` (0-ULP pure-FP32) | `0` err | PASS ($2^{32}$) | PASS ($2^{32}$) | PASS ($2^{32}$) | PASS ($2^{32}$) | **PASS ($2^{32}$)** | PASS ($2^{22}$) | — |
| `OnlineSoftmax(2048)` | `5c53b4e5dc8cbbfc` | PASS | PASS | PASS | PASS | PASS | PASS | **PASS** |
| `RMSNorm32(4096)` | `46382772b7ce9e42` | PASS | PASS | PASS | PASS | PASS | PASS | **PASS** |
| `Q4_0 × Q8_0 (1024×4096)` | `88f781674f057025` | PASS | PASS | PASS | PASS | PASS | PASS | **PASS** |
| `8-Stage Transformer (B=16)` | `8c988058286cebd9` / `tok=225` | PASS | PASS | PASS | PASS | PASS | PASS | **PASS** |
| `32-Step Autoreg RoPE+KV` | `4050217ca0ebf835` | PASS | PASS | PASS | PASS | PASS | PASS | **PASS** |
| `MXFP4 (1024×1024)` | `ce3d2d8ef3081efc` | PASS | — | PASS | — | PASS | PASS | **PASS** |
| `FP8 E4M3 (4096)` | `488d1106` | PASS | — | PASS | — | PASS | PASS | — (stdlib) |
| `MoE Top-8/256 (dense ties)` | `640378212d2f2641` | PASS | — | PASS | — | PASS | PASS | — |
| `DDP AllReduce + 16-Step AdamW` | `ae5ca3912830072f` (`0/1024`) | PASS | — | PASS | — | PASS | PASS | **PASS** |
| **Real 30-Layer SmolLM2-135M (`Q4_0`, `797,952` f32)** | `tok=e15766f19965d16c`, `log=b223fa284b4b0fff`, `K30=8f4eefb3a9d1e2d8`, `V30=3b92702d7be0bdad` | **PASS (`9,128` tok/s)** | **PASS (`87` tok/s)** | **PASS (`4,024` tok/s)** | **PASS (`234` tok/s)** | — | **PASS (`2,037` tok/s, `0` approx PTX)** | **PASS (`5,503` tok/s, `7.45 ms`)** |

## 5-Backend Bit-Exact Scientific Linear Algebra & Deterministic Training (`scilin_det_train` & `asif_scilin_tpu.py`)

Strictly pure-FP32 (zero FP64, zero vendor SFU calls) end-to-end verification across **AMD Zen 5 CPU**, **Apple M5 Pro ARM64 CPU**, **Apple M5 Pro Metal 4 GPU**, **NVIDIA Tesla T4 CUDA C++ (`--fmad=false`)**, and **JAX/XLA Pure-FP32 EFT (`kernels/tpu/asif_scilin_tpu.py`, `cuda:0`)** — **0 bit differences** across all 9 canonical hashes (evidence in `.local/evidence/{zen5,apple_m5_cpu,apple_m5_metal4,nvidia_t4,jax_xla_t4}_scilin_det_evidence.txt`):

| Kernel / Pipeline | Canonical Hash(es) | Zen 5 / M5 CPU / Metal 4 / CUDA / JAX-XLA | Native Metal 4 Drift | Native CUDA Drift | Native JAX/XLA GPU Drift |
|---|---|---|---:|---:|---:|
| **1024-pt Radix-2 FFT + PowerSpec** (`cospif`/`sinpif` + Pillars #10, #27) | `fft=9a7e4a9599c2c58b`, `psd=41ecc280f94971da` | **0 diffs (all 5)** | `1,000/1,024` FFT, `871` PSD | `1,007/1,024` FFT, `961` PSD | `992/1,024` FFT, `879` PSD |
| **64×64 SPD Cholesky + Fwd/Bwd TRSM** (`rsqrtf` + `Dot2` + Pillar #11) | `L=7d15f28ba39b9af0`, `x=a27a13681f12b11a` | **0 diffs (all 5)** | `168/4,096` `L`, `9/64` `x` | `843/4,096` `L`, `41/64` `x` | `1,335/4,096` `L`, `52/64` `x` |
| **64×64 FlashAttention-2 Fwd + Full Bwd** (`exp2f` + `Dot2` + Pillar #24) | `O=29cb088c9e6b01dd`, `dQ=2bfbae3dc3fdce95`, `dK=4d896d1feb443144`, `dV=71076b5fc4729a8f` | **0 diffs (all 5)** | `3,024/4,096` `O`, `2,571` `dQ` | `3,054/4,096` `O`, `2,645` `dQ` | `3,180/4,096` `O`, `3,453` `dQ` |
| **64×64 Compensated `Dot2` GEMM** (`B=1` vs `B=64` = `0/4096`) | `C=459c026c48754881` | **0 diffs (all 5)** | `3,339/4,096` (81.5%) | `3,339/4,096` (81.5%) | `2,964/4,096` `B=1` vs `B=64` (`Precision.HIGHEST`) |

### Silent XLA/NVPTX FMA-Contraction Discovery & Honest Barrier Overhead
- Without `lax.optimization_barrier`, XLA/NVPTX silently contracts `lax.sub(lax.mul(vr, wr), lax.mul(vi, wi))` and `lax.add(lax.mul(re, re), lax.mul(im, im))` into fused FMA, breaking cross-backend FFT/PSD identity (`9b61e70e35428aab` ≠ `9a7e4a9599c2c58b`, `bfe55c60e1efd771` ≠ `41ecc280f94971da`).
- Wrapping strictly-unfused EFT/butterfly/PowerSpec ops in `lax.optimization_barrier` defeats silent XLA FMA contraction and achieves **9/9 exact bit identity**, at an honest fusion-splitting slowdown on GPU (`fft1024_psd`: `318.7 µs → 22.1 ms`, `dot2_gemm64`: `691 µs → 2.99 ms`, `flash_attn2`: `6.98 ms → 16.0 ms`) — highlighting why direct compiler controls (`nvcc --fmad=false`, Metal `MTLMathModeSafe`, `-ffp-contract=off`) are 20–70× faster than HLO barriers.
