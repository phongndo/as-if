# Real Open-Weights 30-Layer LLM Bit-Exactness Across 4 Physical Silicons

## Summary

We upgraded our 4-silicon bit-exact LLM stack from a single synthetic Transformer layer to a **real, 30-layer, 135M-parameter open-weights model** — **HuggingFaceTB SmolLM2-135M-Instruct** (Apache 2.0, quantized to official GGUF v3 `Q4_0` at `.local/refs/smol-q4_0.gguf`, 74 MB) — and verified **0 bit differences across all 797,952 output floats** (49,152 final vocab logits + 30 layers × 374,400 K-cache floats + 30 layers × 374,400 V-cache floats) and **24/24 identical generated English tokens** across:

1. **AMD Zen 5 AVX-512 VNNI** (`z`, Ryzen 9 9950X, `1T` & `8T`, `B=1` & `B=41`)
2. **AMD RDNA 2 Vulkan 1.1 GPU** (`z`, `RADV RAPHAEL_MENDOCINO`, Mesa 26.3.1, raw SPIR-V 1.3)
3. **Apple M5 Pro ARM64 `SDOT`** (`a`, Mac mini, `1T` & `8T`, `B=1` & `B=41`)
4. **Apple M5 Pro 20-Core Metal 4 GPU** (`a`, unified memory, `MTLMathModeSafe` + `precise::divide`/`precise::sqrt`)

## Model & Prompt Specification

- **Weights**: `HuggingFaceTB/SmolLM2-135M-Instruct` quantized to pure GGUF v3 `Q4_0` (`LLAMA_FTYPE_MOSTLY_Q4_0`, `pure=true`, `quantize_output_tensor=true`) via pinned `llama.cpp` (`9f7ebbcb`).
- **Architecture**: `30` layers, `D = 576` (`18 × 32`), `D_ff = 1536` (`48 × 32`), `9` query heads / `3` KV heads (**GQA 3:1**), `d_head = 64`, `vocab = 49,152` (tied `token_embd.weight`), `eps = 1e-5f`, `rope.freq_base = 100000.0` (`neg_step = 0xbf04e08b`).
- **41-Token English Prompt**:
  > `"In mathematics, a prime number is a natural number greater than 1 that has no positive divisors other than 1 and itself. A natural number greater than 1 that is not prime is called a"`
- **24-Token Greedy English Completion (Bit-Identical Across All 4 Silicons)**:
  > `" composite number.\n\nIn the case of a prime number, the only possible values are 2, 3,"`
  - Token IDs: `15674 1230 30 198 198 788 260 1671 282 253 9552 1230 28 260 805 1636 2396 359 216 34 28 216 35 28`

## 4-Silicon Canonical Hashes & Throughput Results

| Physical Engine | Prefill (`41` tok) | Decode (`24` tok) | `tok` Hash | `logits` (`49,152`) | `K30` (`374,400`) | `V30` (`374,400`) | Bit Diffs |
|---|---:|---:|---|---|---|---|---:|
| **AMD Zen 5 AVX-512 VNNI (1T, `B=41`)** | 106.7 ms (384 tok/s) | 115.0 ms (200.0 tok/s) | `e15766f19965d16c` | `b223fa284b4b0fff` | `8f4eefb3a9d1e2d8` | `3b92702d7be0bdad` | **0 / 797,952** |
| **AMD Zen 5 AVX-512 VNNI (8T, `B=41`)** | 26.6 ms (**1,544 tok/s**) | 34.2 ms (**671.6 tok/s**) | `e15766f19965d16c` | `b223fa284b4b0fff` | `8f4eefb3a9d1e2d8` | `3b92702d7be0bdad` | **0 / 797,952** |
| **AMD RDNA 2 Vulkan GPU (`RADV`)** | 471.5 ms (87.0 tok/s) | 510.4 ms (45.1 tok/s) | `e15766f19965d16c` | `b223fa284b4b0fff` | `8f4eefb3a9d1e2d8` | `3b92702d7be0bdad` | **0 / 797,952** |
| **Apple M5 Pro ARM64 `SDOT` (1T, `B=41`)** | 74.4 ms (551 tok/s) | 56.6 ms (406.5 tok/s) | `e15766f19965d16c` | `b223fa284b4b0fff` | `8f4eefb3a9d1e2d8` | `3b92702d7be0bdad` | **0 / 797,952** |
| **Apple M5 Pro ARM64 `SDOT` (8T, `B=41`)** | 24.7 ms (**1,662 tok/s**) | 25.8 ms (**891.0 tok/s**) | `e15766f19965d16c` | `b223fa284b4b0fff` | `8f4eefb3a9d1e2d8` | `3b92702d7be0bdad` | **0 / 797,952** |
| **Apple M5 Pro Metal 4 GPU (20-core)** | 175.6 ms (233.5 tok/s) | 118.5 ms (194.1 tok/s) | `e15766f19965d16c` | `b223fa284b4b0fff` | `8f4eefb3a9d1e2d8` | `3b92702d7be0bdad` | **0 / 797,952** |

- **Batch & Thread Invariance**: `B=1` sequential prefill vs `B=41` batched prefill and `1T` vs `8T` row-partitioned execution all produce **0 / 797,952 bit differences** on both Zen 5 and Apple M5 Pro.

## Apples-to-Apples Comparison vs Stock `llama.cpp` (`9f7ebbcb`)

Measured on the exact same `.local/refs/smol-q4_0.gguf` file on `z` (Zen 5, compiled with `-O3 -march=native -fno-fast-math -ffp-contract=off`):

- **8T Decode (`24` tokens)**:
  - `as-if` Zen 5 AVX-512 VNNI: **`671.6 tok/s`** (`34.24 ms`) — **matches and slightly beats stock `llama.cpp` (`662.8 tok/s`, `36.21 ms`)** while guaranteeing cross-silicon 4-engine bit-exactness!
  - `as-if` Apple M5 Pro ARM64 `SDOT` (8T): **`891.0 tok/s`** (`25.81 ms`).
- **Prefill (`41` tokens) & 1T Decode (Honest Caveats)**:
  - Stock `llama.cpp` 8T batched prefill runs at `6,013 tok/s` (`6.82 ms`) vs `as-if` `1,544 tok/s` (`26.55 ms`, 3.9× slower), and stock 1T decode runs at `447.3 tok/s` vs `as-if` `200.0 tok/s` (2.2× slower). Why? `llama.cpp` uses heavily tiled GEMM packing microkernels for `B > 1` and AVX-512 repacked `Q4_0` layouts, whereas `as-if` executes un-repacked canonical `Q4_0 × E8M0 Q8_0` blocks in straight-line block order.
  - **Honest determinism note**: On CPU-only `smol-q4_0.gguf` compiled with `-fno-fast-math -ffp-contract=off`, stock `llama.cpp` itself showed `0/49,152` `B=1` vs `B=41` diffs on a single Zen 5 CPU; divergence in stock stacks occurs across **different hardware backends** (x86 vs ARM64 vs Vulkan vs Metal), across **non-Q4_0 BLAS/GPU prefill GEMM kernels**, and under vendor `rsqrt`/`exp`/`sin`/`cos` lowering.
  - **Output comparison**: Stock `llama.cpp` generates `" composite number.\n\nIn the case of a prime number, the only possible values are the natural number 2,"` (matching `as-if` on the first 18 consecutive tokens before diverging naturally from OCP E8M0 power-of-two activation quantization vs arbitrary FP16 `Q8_0` activation scaling).

## Real-Silicon Compiler Bug Discovered on Apple M5 Pro Metal 4

Upgrading from a 1-layer synthetic model to 30 real Transformer layers exposed a subtle real-silicon compiler bug on **Apple M5 Pro Metal 4**:

- Even with **`MTLMathModeSafe`** and **`#pragma clang fp contract(off)`**, Apple's Metal 4 shader compiler lowered `1.0f / sqrt(x)` inside `layer_rmsnorm32_kernel` to an approximate `rsqrt` instruction!
- A targeted sweep over 65,536 inputs on M5 Pro Metal 4 measured a **26.9% bit-error rate (`17,607 / 65,536`)** for `1.0f / sqrt(x)` under `MTLMathModeSafe` (minimal counterexample: `x = 0x3e0007b2` → IEEE-754 `0x4034ff83`, Metal `0x4034ff82`).
- In 30-layer SmolLM2-135M, that single 1-ULP error at **Layer 4 `attn_norm`** amplified across 26 remaining layers and **flipped a generated English token** (`"2 and 3,"` instead of `"2, 3,"`).
- Switching to explicit **`precise::divide(1.0f, precise::sqrt(x))`** (and `precise::divide` in attention/sigmoid) reduced Metal 4 errors from **17,607/65,536 → 0/65,536** and restored **0 / 797,952 bit differences** across all 4 physical silicons!

## Evidence Tier & Replay

- **Evidence Tier**: Source-proved mathematical foundations (`AsIf/Optimizations/{RMSNorm,OnlineSoftmax,QuantDot,TransformerBlock,RoPE}.lean`) + Zen 5 raw-ELF proved kernels (`rmsnorm.S`, `online_rescale.S`, `quantdot_vnni.S`) + **real-silicon 4-engine hardware validation** on 30-layer open weights.
- **Replay on `z`**: `direnv exec . make llm-smol gpu-smol` (requires `.local/refs/smol-q4_0.gguf`).
- **Replay on `a`**: `clang -Wall -Wextra -Werror -O3 -mcpu=native -fno-fast-math -ffp-contract=off -pthread tests/kernels/llm_smol.c -lm -o build/llm_smol && ./build/llm_smol .local/refs/smol-q4_0.gguf` and `clang -Wall -Wextra -Werror -O3 -fno-fast-math -ffp-contract=off -fobjc-arc -framework Foundation -framework Metal -pthread tests/kernels/metal_llm_smol.m -lm -o build/metal_llm_smol && ./build/metal_llm_smol .local/refs/smol-q4_0.gguf kernels/metal/asif_transformer.metal`.
