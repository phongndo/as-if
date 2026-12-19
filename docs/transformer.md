# End-to-End Bit-Exact Llama-3 Transformer Layer Across Four Physical Silicon Engines

## Summary

We compose all formally verified `as-if` numerical primitives into a complete, end-to-end 8-stage Llama-3 Transformer Decoder Layer + LM Head (`D=512`, `n_heads=8`, `d_head=64`, `T_kv=256`, `D_ff=1024`, `vocab=256`) and execute the **exact same layer** on **four distinct physical compute engines from two competing hardware vendors** — **AMD Zen 5 CPU (x86-64 AVX-512F/VNNI)**, **AMD RDNA 2 GPU (Vulkan 1.1 SPIR-V 1.3)**, **Apple M5 Pro CPU (ARM64 NEON + `SDOT`)**, and **Apple M5 Pro 20-Core GPU (Metal 4)** — plus a **Lavapipe software control**:

- **Zero bit differences (`0 / 8,192` hidden-state `binary32` words, `0 / 4,096` LM-head logits, `0` greedy token flips)** across all four physical silicon engines AND between `B = 1` autoregressive decode and `B = 16` batched prefill.
- **9.94× end-to-end speedup** on AMD Zen 5 (`0.081 ms` / `12,406 tok/s` single core) and **20.81× end-to-end speedup** on Apple M5 Pro ARM64 (`0.078 ms` / `12,862 tok/s` single core) vs a standard non-canonical FP32 baseline (which diverges on `419 / 512` hidden channels by up to `256` ULP in a single layer!).
- **`29,731 tok/s`** (`0.538 ms` for `B = 16`) in a single Metal 4 command buffer on the Apple M5 Pro 20-Core GPU with zero host readbacks between stages.

## Layer Pipeline & Formal Foundations

Every stage maps directly to Lean 4 theorems audited strictly under `{propext, Classical.choice, Quot.sound}` (`tests/Audit.lean`, `12,094` audited theorems, zero `sorry`/`admit`/`native_decide`):

| Stage | Operation | Formal Lean Proof | Hardware Realization |
|---|---|---|---|
| 1 & 6 | Pre/Post-Attn `RMSNorm` (`32`-lane canonical FMA + 5-stage tree + `1/sqrt`) | [`AsIf/Optimizations/RMSNorm.lean`](../AsIf/Optimizations/RMSNorm.lean) + raw-ELF [`AsIf/X86/RMSNorm.lean`](../AsIf/X86/RMSNorm.lean) | Zen 5 proved ELF loops (`rmsnorm.S`), ARM64 NEON, Vulkan `llm_rmsnorm_32.spvasm`, Metal `simd_shuffle_down` |
| 2 | Dynamic `FP32 → Q8_0` Quantization (`OCP E8M0` power-of-two block scale, zero `fdiv`) | `AsIf.TransformerBlock.e8m0_quant_scale_exact` / `mxfp4_e8m0_mul_factor_exact` | Exact exponent shift + hardware `rint`/`RoundEven` |
| 3, 5, 7, 8 | 6× `Q4_0 × Q8_0` Linear Projections (`Q`, `O`, `Gate`, `Up`, `Down`, `LM`) | [`AsIf/Optimizations/QuantDot.lean`](../AsIf/Optimizations/QuantDot.lean) + raw-ELF [`AsIf/X86/QuantDot.lean`](../AsIf/X86/QuantDot.lean) (`VPDPBUSD`) | Zen 5 AVX-512 VNNI 4-row, ARM64 `SDOT` 4-row, Vulkan `llm_q4_q8.spvasm`, Metal 4 |
| 4 | Multi-Head 1-Pass Scale-Invariant Power-of-Two Online FlashAttention | [`AsIf/Optimizations/OnlineSoftmax.lean`](../AsIf/Optimizations/OnlineSoftmax.lean) + raw-ELF [`AsIf/X86/OnlineRescale.lean`](../AsIf/X86/OnlineRescale.lean) | 64-lane binary tree + 16-token tiles, zero `exp()` on rescale, zero FP64 |
| 7 | Exact Polynomial `SwiGLU` + Canonical Residual Adds | [`AsIf/Optimizations/ActivationGate.lean`](../AsIf/Optimizations/ActivationGate.lean) | Shared 7th-order minimax `exp2` polynomial (`0` vendor `expf` calls!) |
| 8 | End-to-End Composition & Greedy `Argmax` | [`AsIf/Optimizations/TransformerBlock.lean`](../AsIf/Optimizations/TransformerBlock.lean) (`transformerLayer_batch_invariant`, `transformerLayer_batch_append`, `transformerLayer_pow2_online_eq_twopass`) | Lowest-index-wins deterministic argmax |

## Four-Silicon Verification & Performance Matrix (`D=512, H=8, T=256, FF=1024, V=256`)

| Physical Silicon Engine | `B=1` Hidden Hash | `B=1` Logits Hash | `B=16` Full Hash (`8,192` f32s) | Greedy Token | Bit Diffs (`B=1..16`) | Measured Latency & Throughput |
|---|---|---:|---:|---:|---:|---|
| **AMD Ryzen 9 9950X Zen 5 CPU** (`z`, 1 core) | `8c988058286cebd9` | `85e17018a97439a4` | `f1b188410e6452ba` | `225` | `0 / 8,192` | **`0.081 ms`** (`12,406 tok/s`, **9.94×** vs naive FP32 `0.801 ms`) |
| **AMD RDNA 2 GPU** (`z`, RADV `RAPHAEL_MENDOCINO`, 2 CU) | `8c988058286cebd9` | `85e17018a97439a4` | `f1b188410e6452ba` | `225` | `0 / 8,192` | **`0.288 ms`** (`B=1`, `3,473 tok/s`), **`2.069 ms`** (`B=16`, `7,734 tok/s`) |
| **Apple M5 Pro ARM64 CPU** (`a`, 1 core) | `8c988058286cebd9` | `85e17018a97439a4` | `f1b188410e6452ba` | `225` | `0 / 8,192` | **`0.078 ms`** (`12,862 tok/s`, **20.81×** vs naive FP32 `1.618 ms`) |
| **Apple M5 Pro 20-Core GPU** (`a`, Metal 4) | `8c988058286cebd9` | `85e17018a97439a4` | `f1b188410e6452ba` | `225` | `0 / 8,192` | **`0.456 ms`** (`B=1`, `2,192 tok/s`), **`0.538 ms`** (`B=16`, **`29,731 tok/s`**) |
| **Lavapipe CPU Software Control** (`z`, Vulkan 1.1) | `8c988058286cebd9` | `85e17018a97439a4` | `f1b188410e6452ba` | `225` | `0 / 8,192` | `0.948 ms` (`B=1`), `2.112 ms` (`B=16`, `7,577 tok/s`) |

## Honest Evidence Boundaries

- **Machine-code proved (raw ELF `.text` decoded in Lean + live-pinned)**: Zen 5 `as_if_rmsnorm_sq32_loop` (`73 B`), `as_if_rmsnorm_scale32_loop` (`93 B`), `as_if_vnni_dot64_loop` (`47 B`), and `as_if_online_rescale_add16` (`40 B`).
- **Source-level Lean composition proofs + live four-silicon hardware validation**: `AsIf/Optimizations/TransformerBlock.lean` proves batch invariance, concatenation invariance, `E8M0` scale exactness, and online-vs-two-pass substitution at the mathematical specification level; the full C/Vulkan/Metal multi-stage layer orchestrators (`llm_transformer.h`, `vulkan_llm_transformer.c`, `asif_transformer.metal`) are hardware-verified bit-exact across all four silicon engines rather than whole-program binary-verified.
- **Replay commands**:
  - `direnv exec . make proof llm-transformer gpu-transformer-soft gpu-transformer`
  - `direnv exec . lake env "$(lean --print-prefix)/bin/leanchecker" --fresh --verbose AsIf.Optimizations.TransformerBlock`
