# SmolLM2 inference across 6 physical silicons and all 4 major vendors

For one 41-token prompt, six physical-silicon implementations of
SmolLM2-135M-Instruct with pure GGUF v3 Q4_0 weights across **all four
major silicon vendors (AMD, Apple, NVIDIA, Google)** produced identical
64-bit hashes for all 24 generated tokens, all 49,152 final logits, and
both 30-layer KV-cache buffers (`797,952` binary32 outputs, **0 bit
differences**). The comparisons cover the following configurations:

1. **AMD Zen 5 AVX-512 VNNI** (`z`, Ryzen 9 9950X, `1T` & `8T` & `16T`, `B=1` & `B=41`)
2. **AMD RDNA 2 Vulkan 1.1 GPU** (`z`, `RADV RAPHAEL_MENDOCINO`, Mesa 26.3.1, raw SPIR-V 1.3)
3. **Apple M5 Pro ARM64 `SDOT`** (`a`, Mac mini, `1T` & `8T`, `B=1` & `B=41`)
4. **Apple M5 Pro 20-Core Metal 4 GPU** (`a`, unified memory, `MTLMathModeSafe` + `precise::divide`/`precise::sqrt`)
5. **NVIDIA Tesla T4 CUDA GPU** (`sm_75`, driver `580.82.07`, `--fmad=false --prec-div=true --prec-sqrt=true`, `__dp4a`, **`0 / 2,923` approx PTX leaks**, `B=1` & `B=41`, `kernels/cuda/asif_smol_cuda.cu`)
6. **Google Cloud TPU v5e** (`TPU_0`, JAX/XLA, native INT8→INT32 MXU `lax.dot_general` + 0-ULP EFT, `B=1` & `B=41`, `kernels/tpu/asif_smol_tpu.py`)

## Model & Prompt Specification

- **Weights**: `HuggingFaceTB/SmolLM2-135M-Instruct` quantized to pure GGUF v3 `Q4_0` (`LLAMA_FTYPE_MOSTLY_Q4_0`, `pure=true`, `quantize_output_tensor=true`) via pinned `llama.cpp` (`9f7ebbcb`).
- **Architecture**: `30` layers, `D = 576` (`18 × 32`), `D_ff = 1536` (`48 × 32`), `9` query heads / `3` KV heads (**GQA 3:1**), `d_head = 64`, `vocab = 49,152` (tied `token_embd.weight`), `eps = 1e-5f`, `rope.freq_base = 100000.0` (`neg_step = 0xbf04e08b`).
- **41-Token English Prompt**:
  > `"In mathematics, a prime number is a natural number greater than 1 that has no positive divisors other than 1 and itself. A natural number greater than 1 that is not prime is called a"`
- **24-Token Greedy English Completion (Bit-Identical Across All 4 Silicons)**:
  > `" composite number.\n\nIn the case of a prime number, the only possible values are 2, 3,"`
  - Token IDs: `15674 1230 30 198 198 788 260 1671 282 253 9552 1230 28 260 805 1636 2396 359 216 34 28 216 35 28`

## Output hashes and recorded throughput

The [direct comparison](../VERIFICATION.md#compare-cpu-and-vulkan-bytes-on-the-amd-host)
checks the AMD CPU and Vulkan results byte for byte. The Apple comparison
uses hashes. Of 797,952 floating-point slots, 11,520 are unused cache
slots initialized to zero. Only the last logits are included. Decode
throughput counts 23 forward passes because prefill produces the first token.

| Physical Engine | Prefill (`41` tok) | Decode (`24` tok) | `tok` Hash | `logits` (`49,152`) | `K30` (`374,400`) | `V30` (`374,400`) | Hash match |
|---|---:|---:|---|---|---|---|---:|
| **AMD Zen 5 AVX-512 VNNI (1T, Packed `16×8`)** | 23.76 ms (**1,726 tok/s**) | 38.45 ms (**598.2 tok/s**) | `e15766f19965d16c` | `b223fa284b4b0fff` | `8f4eefb3a9d1e2d8` | `3b92702d7be0bdad` | Yes |
| **AMD Zen 5 AVX-512 VNNI (8T, Packed `16×8`)** | 4.49 ms (**9,128 tok/s**) | 24.83 ms (**926.4 tok/s**) | `e15766f19965d16c` | `b223fa284b4b0fff` | `8f4eefb3a9d1e2d8` | `3b92702d7be0bdad` | Yes |
| **AMD Zen 5 AVX-512 VNNI (16T, Packed `16×8`)** | 3.23 ms (**12,693 tok/s**) | — | `e15766f19965d16c` | `b223fa284b4b0fff` | `8f4eefb3a9d1e2d8` | `3b92702d7be0bdad` | Yes |
| **AMD RDNA 2 Vulkan GPU (`RADV`)** | 471.5 ms (87.0 tok/s) | 510.4 ms (45.1 tok/s) | `e15766f19965d16c` | `b223fa284b4b0fff` | `8f4eefb3a9d1e2d8` | `3b92702d7be0bdad` | Yes |
| **Apple M5 Pro ARM64 `SDOT` (1T, Packed `4×4`)** | 46.92 ms (**874 tok/s**) | 52.55 ms (**437.7 tok/s**) | `e15766f19965d16c` | `b223fa284b4b0fff` | `8f4eefb3a9d1e2d8` | `3b92702d7be0bdad` | Yes |
| **Apple M5 Pro ARM64 `SDOT` (8T, Packed `4×4`)** | 10.19 ms (**4,024 tok/s**) | 25.22 ms (**911.9 tok/s**) | `e15766f19965d16c` | `b223fa284b4b0fff` | `8f4eefb3a9d1e2d8` | `3b92702d7be0bdad` | Yes |
| **Apple M5 Pro Metal 4 GPU (20-core)** | 175.6 ms (233.5 tok/s) | 118.5 ms (194.1 tok/s) | `e15766f19965d16c` | `b223fa284b4b0fff` | `8f4eefb3a9d1e2d8` | `3b92702d7be0bdad` | Yes |
| **NVIDIA Tesla T4 CUDA (`sm_75`, `__dp4a`, `0` approx PTX)** | 20.13 ms (**2,037 tok/s**) | 122.35 ms (**188.0 tok/s**) | `e15766f19965d16c` | `b223fa284b4b0fff` | `8f4eefb3a9d1e2d8` | `3b92702d7be0bdad` | **Yes** |
| **Google Cloud TPU v5e (`TPU_0`, JAX/XLA INT8 MXU)** | 7.45 ms (**5,503 tok/s**) | 275.81 ms (83.4 tok/s) | `e15766f19965d16c` | `b223fa284b4b0fff` | `8f4eefb3a9d1e2d8` | `3b92702d7be0bdad` | **Yes** |

- **Batch & Thread Invariance**: `B=1` sequential prefill vs `B=41` batched prefill produces **0 / 797,952 bit differences** across AMD Zen 5 (`1T`/`8T`), Apple M5 Pro (`1T`/`8T`), **NVIDIA Tesla T4 CUDA**, and **Google Cloud TPU v5e**.
- **Contrast vs Stock `cuBLAS` on the Exact Same NVIDIA T4**: On SmolLM2-135M's exact projection shapes (`B=1` vs `B=41`), stock `cuBLAS SGEMM` drifts on **`482 / 576` (83.7%)** for `576×576`, **`1,395 / 1,536` (90.8%)** for `1536×576`, and **`504 / 576` (87.5%)** for `576×1536` (`max_abs = 1.55e-5`), whereas `as-if` CUDA achieves `0 / 797,952` bit differences across all 30 layers.

## Comparison with llama.cpp

These exploratory measurements used the same GGUF on Zen 5 with
`-O3 -march=native -fno-fast-math -ffp-contract=off`. The runtimes use
different activation scales. The generated sequences agree for the first
18 tokens and then diverge. These timings cannot establish a speedup at
equivalent output quality.

| Workload | as-if (tokens/s) | llama.cpp 9f7ebbcb (tokens/s) |
| --- | ---: | ---: |
| Eight threads, prefill | 9,128 | 6,013 |
| Eight threads, decode | 926.4 | 662.8 |
| One thread, decode | 598.2 | 447.3 |

The stock Q4_0 CPU run also matched all 49,152 final logits between
sequential and batched prefill in this configuration. A useful next
comparison would hold activation quantization fixed and use the
[paired benchmark protocol](../benchmarks/README.md).

## Metal rounding observation

On the tested M5 Pro, the expression `1.0f / sqrt(x)` in the normalization
shader sometimes differed from a separately rounded square root and division.
The output comparison alone cannot identify the emitted instruction.

- A targeted sweep over 65,536 inputs on M5 Pro Metal 4 measured a **26.9% bit-error rate (`17,607 / 65,536`)** for `1.0f / sqrt(x)` under `MTLMathModeSafe` (minimal counterexample: `x = 0x3e0007b2` → IEEE-754 `0x4034ff83`, Metal `0x4034ff82`).
- In 30-layer SmolLM2-135M, that single 1-ULP error at **Layer 4 `attn_norm`** amplified across 26 remaining layers and **flipped a generated English token** (`"2 and 3,"` instead of `"2, 3,"`).
- Switching to explicit **`precise::divide(1.0f, precise::sqrt(x))`** (and `precise::divide` in attention/sigmoid) reduced Metal 4 errors from **17,607/65,536 → 0/65,536** and restored matching hashes across all four configurations.

## Evidence Tier & Replay

- **Evidence Tier**: Source-proved mathematical foundations (`AsIf/Optimizations/{RMSNorm,OnlineSoftmax,QuantDot,TransformerBlock,RoPE,TransformerCompose}.lean`) + raw-binary ELF/Mach-O proved kernels (`rmsnorm.S`, `online_rescale.S`, `quantdot_vnni.S`, `packed_gemm_vnni.S`, `quantdot_sdot.S`, `packed_gemm_sdot.S`, including cross-ISA 2×2 tiled GEMM equivalence `AsIf.AArch64.PackedGemmSDOT.sdot_gemm_2x2_eq_vnni_gemm_2x2`) + **real-silicon 6-engine, 4-vendor hardware validation** on 30-layer open weights (archived at `.local/evidence/nvidia_t4_smol_evidence.json` and `.local/evidence/google_tpu_v5e_smol_evidence.json`).
- **Replay on `z`**: `direnv exec . make llm-smol gpu-smol` (requires `.local/refs/smol-q4_0.gguf`); host pre-validation of CUDA & TPU engines via `direnv exec . make tpu-dryrun`.
- **Replay on NVIDIA CUDA**: `nvcc -std=c++17 -O3 -arch=sm_75 --fmad=false --prec-div=true --prec-sqrt=true kernels/cuda/asif_smol_cuda.cu -lcublas -o asif_smol_cuda && ./asif_smol_cuda smol-bf16.gguf`.
- **Replay on Google Cloud TPU**: `python3 kernels/tpu/asif_smol_tpu.py --gguf /tmp/smol-bf16.gguf`.
- **Replay on `a`**: `clang -Wall -Wextra -Werror -O3 -mcpu=native -fno-fast-math -ffp-contract=off -pthread tests/kernels/llm_smol.c -lm -o build/llm_smol && ./build/llm_smol .local/refs/smol-q4_0.gguf` and `clang -Wall -Wextra -Werror -O3 -fno-fast-math -ffp-contract=off -fobjc-arc -framework Foundation -framework Metal -pthread tests/kernels/metal_llm_smol.m -lm -o build/metal_llm_smol && ./build/metal_llm_smol .local/refs/smol-q4_0.gguf kernels/metal/asif_transformer.metal`.
