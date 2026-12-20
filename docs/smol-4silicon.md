# SmolLM2 inference on two CPUs and two GPUs

For one 41-token prompt, four implementations of SmolLM2-135M-Instruct
with Q4_0 weights produced matching hashes for 24 generated tokens,
final logits and both cache buffers. The comparisons cover the following
configurations.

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

- **Batch & Thread Invariance**: `B=1` sequential prefill vs `B=41` batched prefill and `1T` vs `8T` row-panel execution all produce **0 / 797,952 bit differences** on both Zen 5 and Apple M5 Pro.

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

- **Evidence Tier**: Source-proved mathematical foundations (`AsIf/Optimizations/{RMSNorm,OnlineSoftmax,QuantDot,TransformerBlock,RoPE}.lean`) + Zen 5 raw-ELF proved kernels (`rmsnorm.S`, `online_rescale.S`, `quantdot_vnni.S`) + **real-silicon 4-engine hardware validation** on 30-layer open weights.
- **Replay on `z`**: `direnv exec . make llm-smol gpu-smol` (requires `.local/refs/smol-q4_0.gguf`).
- **Replay on `a`**: `clang -Wall -Wextra -Werror -O3 -mcpu=native -fno-fast-math -ffp-contract=off -pthread tests/kernels/llm_smol.c -lm -o build/llm_smol && ./build/llm_smol .local/refs/smol-q4_0.gguf` and `clang -Wall -Wextra -Werror -O3 -fno-fast-math -ffp-contract=off -fobjc-arc -framework Foundation -framework Metal -pthread tests/kernels/metal_llm_smol.m -lm -o build/metal_llm_smol && ./build/metal_llm_smol .local/refs/smol-q4_0.gguf kernels/metal/asif_transformer.metal`.
