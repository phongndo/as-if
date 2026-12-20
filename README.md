# as-if

**Formally verified software optimization.** The name comes from the
as-if rule: an implementation can change how a program runs as long as
it preserves the observable behavior the specification requires.

Our first application is bit-exact floating-point conversion in compilers
and model runtimes. We want faster CPU and GPU kernels, proofs that apply
to the code we run, and measurements from real workloads.

## First target: FP32 → BF16

How fast can we convert a tensor without changing a single output bit?

On a Ryzen 9 9950X, converting binary32 `0x00010000` to bfloat16 with
`VCVTNE2PS2BF16` produced `0x0000`. The exact answer is `0x0001`. A model
runtime can encounter both behaviors in the same row: full vectors take a
hardware path and the tail takes a software path. [Reproduce the distinction](docs/bf16.md).

The contract covers every binary32 input, including subnormals and NaNs.

Lean proves the [nearest-even property on a binary grid](AsIf/Float/Grid.lean)
and [the 39-byte scalar and 316-byte packed x86-64 functions](docs/x86.md)
against a partial long-mode model. The packed proof includes in-place
conversion and bounds for each active lane. The check matches the assembled,
linked and mapped bytes
to the Lean constant on the reference host. There are
handwritten scalar [x86-64](kernels/x86_64/bf16.S) and
[AArch64](kernels/aarch64/bf16.S) routines, a [Vulkan compute shader in
SPIR-V assembly](kernels/vulkan/bf16.spvasm), an independent test oracle
and a [packed compiler baseline](experiments/bf16/row.c).
The [Vulkan proof](docs/gpu.md) compares two independently decoded
programs: the submitted SPIR-V and 132 bytes of RDNA 2 instructions
from a RADV pipeline export. Both write one **32-bit** word per result.
It covers partial and inactive waves, arbitrary data interleavings,
descriptor stability and every output byte. The GPU's live instruction
memory remains unobserved. On the 9950X integrated GPU the original
and re-imported pipelines each [matched every binary32 encoding](docs/gpu.md#exhaustive-hardware-result).

## Reproducible batched inference

On a [41-token prompt in SmolLM2](docs/matrix.md), the CPU runtime chose
a different next token when asked to process the same prefix in a batch.
An eight-output BF16 kernel preserves the reduction order of the single-row
code. Lean [compares its bytes with the compiled ggml dot routine](docs/x86.md#compiled-ggml-row-dot).
The [second verified version](docs/x86.md#649-byte-bf16-dot-tile) removes
the final conversions to and from binary64, retaining the positive-zero
add needed for the correct zero sign.
[The matrix proof](docs/x86.md#matrix-traversal) composes both decoded
tiles with the outer loop schedule and compares all output bytes to
calling the compiled row dot once per cell. A [symbolic schedule
checker](docs/x86.md#fixed-pitch-tiles) extends this comparison to 15
more kernels. The [graph tests](docs/matrix.md#a-guard-that-depends-on-the-reference)
also caught a dispatch error: for six rows the library changes arithmetic
order, enough to change a finite result from zero to one.
With vector attention the fixed 4×3 kernel matched every sequential
logit bit in 36 batch tests. The full graph comparison is empirical.
On one 9950X core, [64-token prefill](docs/tiles-results.md) was
2.78–2.81× faster than forcing the original row routine and 1.10–1.11×
faster than our same-shape intrinsics control. A separate 6×4 intrinsics
tile preserved stock batched logits and improved throughput by 1.27×
over stock. Single-token gains were smaller.

The [multi-worker proof](docs/x86.md#shared-output-with-multiple-workers)
allows each decoded tile instruction to see a different prefix of
shared output stores. [Native runs with one through eight workers](docs/team.md)
checked both score bits and serialized KV against a single-worker reference.
With [four workers](docs/team-results.md), 64-token final-only prefill
took 14.2 ms versus 35.1–35.4 ms for forced rows and 15.4 ms for the
matched compiler control. Eight one-token calls regressed from about
38 to 41 ms.

[Greedy verification](docs/greedy.md) extends the scheduling argument
to generation. For a deterministic causal network, Lean proves that
batching a known next token with arbitrary guesses, accepting a prefix
and rolling back the rest preserves all committed tokens, scores and
layer caches. The arithmetic for each position must be batch invariant.
On [12 SmolLM2 requests](docs/greedy.md#executing-the-protocol), the
native implementation matched the sequential IDs, committed logit bits,
serialized sequence state and output text. A second context checked
rejected branches and 305 cache restorations.
Against the same optimized target, [complete edit requests](docs/greedy-results.md)
ran 1.71×, 2.39–2.40× and 1.43× faster. The model missed all three edits.
Copying helped the verifier; two of three question prompts had median
paired speedups below one.

On the raw prompt `A train`, both ordinary batch and sequential runs
first generate ` is`. Feeding that same ID to a [common reader](docs/retained.md)
with the two saved caches changes its next choice. In 35 separate tests,
exchanging just the low bit of one FP16 element flipped the decision
in both directions. Lean proves the serialized field offsets; the
model's responses to those changes are experimental.
On raw `c`, [one rejected comma guess](docs/retained.md#a-rejected-guess-can-change-a-later-token)
changed stock generation from `, 2` to `, 1`. Restoring only the
trimmed cache and feeding a space reproduced the digit change.

## Compiler experiment: eliminate square roots in comparisons

For finite `x ≥ 0` and finite `y > 0`, `RN(√x) < y` is equivalent to
`x ≤ RD(prev(y) · y)`. A product of adjacent values gives the exact
decision boundary. [The derivation, counterexample to ordinary squaring
and LLVM pass](docs/root.md) cover rounding, exceptional inputs and
validation of specific lowered comparisons.
With a variable threshold, a [fused residual](docs/root.md#dynamic-thresholds)
can replace the square root. The proof includes the sign of a result
rounded to zero.

For [FFmpeg RMS silence detection](docs/rms.md) a second preimage
eliminates the rounded division as well. Lean proves the comparison
cutoff for a chain of operations and a two-product integer implementation.
The [signed comparison checker](docs/chains.md) also handles offsets,
positive scaling, FMA and domains that change at a rounded zero.

For a [quotient with two variable operands](docs/divide.md), a comparison
with `0.5` can double the signed numerator instead. More generally, a
single wider product at the rounding midpoint handles every positive
normal binary32 threshold. A [same-precision FMA](docs/divide.md#a-same-precision-fma-including-binary64)
also works for a range of binary64 thresholds including `0.3`. A
[guarded exponent subtraction](docs/divide.md#subtracting-from-the-exponent)
can remove a scale operation from the FMA's dependency chain.
For [a divisor of the form `y-x`](docs/difference.md), a signed FMA
test can eliminate both the subtraction and division at `0.5` or `1`.
In [paired filter trials](docs/quotient-results.md), comparing a quotient
to one improved throughput by 2.26–2.42× for warm rows. With `0.3f`,
using a wider product nearly doubled execution time.
In [torchvision non-maximum suppression](docs/nms.md), even the
precision of the threshold matters: binary32 `3/10` exceeds double
`0.3`, while rounding that threshold to binary32 loses the decision.
At a [half threshold](docs/nms.md#a-fused-test-at-one-half) a single
FMA tests the rounded intersection-over-union comparison. Lean proves
the resulting sequence of kept indices for two vector schedules.
In [Faster R-CNN tests](docs/nms-results.md), the optimized operator
ran 13.54–13.96× faster on the recorded calls. Median whole-model
speedups were below 0.1% on all three images.

## One rounding for half and BF16 FMA

The two [directed FMAs and a low-bit test](docs/odd.md) preserve every
non-NaN result bit when emulating a narrow fused multiply-add with
binary32 operations. The proof includes a BF16 example where even
intermediate rounding to binary64 gives the wrong result.
For BF16, [one ordinary binary32 FMA and an integer correction](docs/bfone.md)
also suffice. Lean counts exactly 732,836,715,056 double-rounding errors
through binary32 and 252,129,758,060 through binary128 among all ordered
finite BF16 triples. Ordinary nearest-even promotion first agrees on every
triple at [261 significant bits](docs/bfone.md#how-much-precision-suffices).
The [LLVM pass](docs/bfone.md#llvm-lowering)
also works on AVX2 with FMA. Applying it before vectorization changes
which loops LLVM can vectorize. A [second lowering](docs/bfone.md#interleaved-llvm-pass)
splits adjacent pairs of BF16 inputs and corrects twice as many lanes
per integer vector. On [warm rows of 4,096 elements](docs/bfone-results.md)
it ran 1.58–1.59× faster than the earlier exact LLVM lowering on Zen 5.
A handwritten two-FMA implementation using the same pairing beat both
compiler passes. Short rows and streaming arrays behaved differently.

## Unified x86-64 numerical ISA, exact `hypot` / spatial queries, and `cbrt`

[AsIf/X86/ISA](docs/x86-isa.md) builds a unified Lean 4 model of Legacy, REX,
VEX, and EVEX AVX-512 numerical x86-64 instructions (16 GPRs, 32 ZMMs, 8
opmasks, byte-addressed memory, exact IEEE-754 binary32/binary64 arithmetic,
`VCVTPS2PD`/`VCVTPD2PS`, and x86 NaN propagation), differentially validated
bit-for-bit against Zen 5 hardware across **144 assembled AVX-512 micro-kernels**
(`make x86-isa`, 5,556 output bytes).

Using this ISA model together with general IEEE-754 error-free transformations
([AsIf/Float/EFT.lean](AsIf/Float/EFT.lean)) and pure integer-grid semantics
([AsIf/Float/Hypot.lean](AsIf/Float/Hypot.lean), [AsIf/Float/Cbrt.lean](AsIf/Float/Cbrt.lean)),
we close the machine-code proof gap across **four assembled AVX-512 ELF routines**
(pinned via `make hypot-text`: `as_if_hypotf_lt_block16`, the full 456-byte
2×-unrolled loop `as_if_hypotf_lt_row`, `as_if_hypot_lt_block8`, and the
154-byte widened binary64 CR block `as_if_hypotf_cr_block8`), ship two LLVM 23
passes (`as-if-hypot` with runtime `r` & 3D `hypot3`, and `as-if-cbrt`), and
confirm end-to-end Zen 5 wins against CORE-MATH, glibc 2.44, `libmvec`, and
PyTorch 2.16.0+cpu. See [docs/hypot.md](docs/hypot.md),
[docs/hypot-results.md](docs/hypot-results.md) (174 comparisons, 5,220 paired
blocks), and [docs/cbrt.md](docs/cbrt.md) (54 comparisons, 1,620 paired blocks):
- **Verified AVX-512 `hypot < r` kernels**: `0.050–0.057 ns/elem` FP32 uniform
  (**35.1×–143.9×** vs glibc scalar, **86×–96×** streaming RAM, **2.0×–2.2× faster**
  than non-exact `libmvec` with 14.8% errors, **14.1× faster** than PyTorch
  `torch.hypot < 1`); **`0.130–0.139 ns/elem`** (**15.9×–56.6×**) even on 50%
  adversarial ±5 ULP near-circle inputs via branchless AVX-512 binary64 Sterbenz;
  `0.112–0.120 ns/elem` FP64 (**25.1×–71.7×** vs glibc scalar, **2.2×–2.3× faster**
  than `libmvec` with 13.9% errors, **11.7× faster** than PyTorch).
- **Correctly-rounded AVX-512 `hypotf`/`hypot` vs CORE-MATH (0 errors)**:
  **14.7×–16.7×** faster than CORE-MATH `cr_hypotf` (`0.189–0.201 ns/elem`,
  **2.86× faster** than PyTorch `torch.hypot`) and **9.7×–9.9×** faster than
  CORE-MATH `cr_hypot` (`0.339–0.341 ns/elem`, **3.34× faster** than PyTorch).
- **End-to-end 2D & 3D spatial radius-query CSR neighbor graphs** ($N = 16{,}384$,
  full pipeline, bit-for-bit SHA-256 identical across 6.85M–8.15M edges):
  **14.8×–15.5×** (2D FP32), **27.1×–27.5×** (2D FP64), **16.2×–17.4×** (3D FP32),
  and **13.6×–13.9×** (3D FP64) with boxless 2-FMA/3-FMA + `vpcompressd`;
  **1.91×–1.95×** (2D FP32), **4.34×–4.42×** (2D FP64), and **2.62×–2.72×** (3D)
  from `as-if-hypot` alone with zero source changes (pass overhead `9.38 µs/site`).
- **Second ubiquitous `libm` target (`cbrt`)**: Lean proves `Cbrt.no_tie` (zero
  halfway ties in any binary format) and exact single-`fcmp` preimages; pure
  16-wide FP32 AVX-512 TwoProd+Halley `as_if_cbrtf_row` has **0 errors across all
  $2^{32}$ binary32 inputs** (vs `libmvec`'s **35.35%** error rate) at
  `0.189–0.195 ns/elem` (**11.9×–12.4×** faster than CORE-MATH `cr_cbrtf`,
  **12.9×–13.2×** faster than glibc `cbrtf`); `as-if-cbrt` LLVM 23 pass delivers
  **107×–177×** (FP32) and **146×–256×** (FP64) on `cbrt(x) < c` loops (pass
  overhead `0.78 µs/site`).
- **General Monotone Preimages & `exp`/`log` (`as-if-explog`)**:
  [AsIf/Optimizations/MonotoneCompare.lean](AsIf/Optimizations/MonotoneCompare.lean)
  proves that *any* monotone IEEE-754 function (`exp`, `exp2`, `log`, `log2`,
  `cbrt`, `tanh`, `sinh`, `atan`, `erf`, `sigmoid`) collapses exact comparisons
  to preimage cuts (1 `fcmp` for `exp`/`exp2` and for `log`/`log2` `>`/`>=`,
  2 `fcmp`s for `log`/`log2` `<`/`<=`). [llvm/ExpLog.h](llvm/ExpLog.h) uses
  certified 106-bit double-double arithmetic, passes **30.9M** native Zen 5
  differential checks with 0 mismatches, and delivers archived paired-block
  speedups ([benchmarks/evidence/explog.tar.gz](benchmarks/evidence/explog.tar.gz),
  60 comparisons / 1,800 blocks) of **71.7×–84.5×** over stock Clang 23 and
  **8.4×–44.7×** over AVX-512 `libmvec` (`8.4×–10.2×` on `expf`, `27.7×–32.4×`
  on `exp`), plus **2.24×** over AMD RDNA 2 hardware `Exp`/`Log` SFU instructions
  with 0 boundary errors ([docs/explog.md](docs/explog.md)).
- **Deep Real-Silicon Validation & Multi-Architecture Foundations**:
  [AsIf/Float/IEEE754.lean](AsIf/Float/IEEE754.lean) models all 4 IEEE-754-2019
  rounding modes and extensions, validated **206/206** bit-exact on Zen 5
  (`make x86-isa`) and imported verbatim across **x86-64 AVX-512** (all **6**
  production `hypot` ELF kernels proved directly from raw `.text` bytes and
  live-pinned, including both full 2×-unrolled loops `as_if_hypotf_lt_row` and
  `as_if_hypot_lt_row` and the zero-fallback branchless F64-Sterbenz block
  `as_if_hypotf_lt_f64_block8`), **AMD RDNA 2 GPU** (live RADV ISA pin
  `make gpu-hypot-isa` matching `AsIf.GPU.AMDHypot.image`; **0 / 4,294,967,296**
  exhaustive all-$2^{32}$ GPU `cbrtf_cr.spv` errors at 5.96B/s vs **91.89%**
  errors for GPU `exp2(log2(|x|)/3)`; **21.74×** exact pairwise `hypot` vs
  FP64 and **1.49×** vs inaccurate FP32 scaled `hypot`; **2.24×** vs hardware
  `Exp`/`Log` SFU), **ARM64 AArch64 NEON** (80-byte ELF proved & pinned),
  **RISC-V RV64GCV RVV 1.0 VLA** (78-byte ELF proved for arbitrary `vlmax` &
  pinned), **NVIDIA PTX 8.x**, and **Google TPU MXU/VPU**, plus 4-target LLVM 23
  codegen verification (`make multiarch-codegen`). See [docs/multi-arch.md](docs/multi-arch.md).
- **Four-Silicon Bit-Exact LLM Inference & Activation Gates** (validated live
  on **AMD Ryzen 9 9950X Zen 5 CPU**, **AMD RDNA 2 Vulkan GPU**, **Apple M5 Pro
  ARM64 CPU**, and **Apple M5 Pro 20-Core Metal 4 GPU**):
  - **Apple Silicon AArch64 Live Byte Pin & Metal 4 GPU**: Live-pinned all 80
    bytes of `AsIf.AArch64.HypotBlock.bytes` on physical Apple M5 Pro silicon;
    exhaustive all-$2^{32}$ Metal 4 GPU sweep caught `16,711,678` non-NaN FTZ
    errors + `16,646,143` NaN canonicalizations in native `bfloat(float)`.
  - **Scale-Invariant Power-of-Two Online Softmax & FlashAttention**
    ([AsIf/Optimizations/OnlineSoftmax.lean](AsIf/Optimizations/OnlineSoftmax.lean),
    40-byte raw-ELF Zen 5 proof [AsIf/X86/OnlineRescale.lean](AsIf/X86/OnlineRescale.lean)):
    Proves 1-pass tiled online rescaling equals 2-pass global normalization
    bit-for-bit in pure `binary32` (zero FP64, zero `exp()` on rescale);
    matches identically across all 4 silicons (`5c53b4e5dc8cbbfc` softmax,
    `b3fbe944e7cd576d` FlashAttention) while standard FlashAttention drifts on
    `1,965 / 2,048` softmax outputs and `113 / 128` attention channels (up to `125` ULP).
  - **Exact 3-Rounding Activation Gates (`as-if-actgate` LLVM 23 pass)**
    ([docs/actgate.md](docs/actgate.md),
    [AsIf/Optimizations/ActivationGate.lean](AsIf/Optimizations/ActivationGate.lean)):
    Eliminates `sigmoid(x) = 1/(1+exp(-x))`, `tanhf`/`tanh`, and `erff`/`erf`
    threshold comparisons via tail-direct 106-bit certification (**0 / 4,294,967,296**
    all-$2^{32}$ binary32 errors, catching boundary bugs in glibc 2.44 AVX-512
    `_ZGVeN16v_tanhf` and `_ZGVeN16v_erff`), delivering **81×–685×** over stock
    Clang 23 and **9.5×–44.7×** over AVX-512 `libmvec`.
  - **Bit-Exact 32-Lane Canonical RMSNorm** ([docs/rmsnorm.md](docs/rmsnorm.md),
    [AsIf/Optimizations/RMSNorm.lean](AsIf/Optimizations/RMSNorm.lean),
    [AsIf/X86/RMSNorm.lean](AsIf/X86/RMSNorm.lean)): Both full arbitrary-`n`
    AVX-512 loops (`73 B` + `93 B`) proved directly from raw ELF `.text` bytes
    and live-pinned; **0 / 262,144** bit diffs across all 4 silicons
    (`46382772b7ce9e42`) at **18.44×** on Zen 5, **11.25×** on Apple M5 Pro
    ARM64, and **205.3 GB/s (1.00× = zero overhead)** on Metal 4 GPU (vs
    `3,325–3,397 / 4,096` channel drift in hardware `rsqrt`).
  - **Bit-Exact `Q4_0 × Q8_0` Linear Layers & Raw-ELF AVX-512 VNNI Proof**
    ([docs/quantdot.md](docs/quantdot.md),
    [AsIf/Optimizations/QuantDot.lean](AsIf/Optimizations/QuantDot.lean),
    [AsIf/X86/QuantDot.lean](AsIf/X86/QuantDot.lean)): Proves `VPDPBUSD`
    unsigned-bias soundness, exact `binary32` representability, and OCP
    Microscaling `E8M0` scale factoring; decodes and proves the 47-byte raw-ELF
    AVX-512 VNNI `VPDPBUSD` loop (`as_if_vnni_dot64_loop`) end-to-end; matches
    all 4 silicons (`88f781674f057025`, `0` diffs across `B=1..16`) at
    **48.1 GMAC/s (17.4×)** on 1 Zen 5 core, **65.2 GMAC/s (39.9×)** on 1 Apple
    M5 Pro core (`SDOT`), and **620.0 GMAC/s (1.24 TOPS, 1.10× faster than naive FP32)**
    on Metal 4 GPU.
  - **End-to-End Bit-Exact Llama-3 Transformer Layer Across 4 Silicons**
    ([docs/transformer.md](docs/transformer.md),
    [AsIf/Optimizations/TransformerBlock.lean](AsIf/Optimizations/TransformerBlock.lean)):
    Composes RMSNorm, OCP `E8M0` dynamic quantization, 6× `Q4_0 × Q8_0`
    projections, 8-head Power-of-Two Online FlashAttention, polynomial SwiGLU,
    residual adds, and greedy argmax into a complete layer with **0 / 8,192 bit
    diffs** (`hidden=8c988058286cebd9`, `logits=85e17018a97439a4`,
    `all_B_h=f1b188410e6452ba`, `greedy_tok=225`) across **AMD Zen 5** (`9.94×`,
    `12,406 tok/s`), **AMD RDNA 2 Vulkan GPU** (`7,734 tok/s`), **Apple M5 Pro
    ARM64** (`20.81×`, `12,862 tok/s`), and **Apple M5 Pro Metal 4 GPU**
    (`29,731 tok/s` in a single command buffer). Extended to **32-step
    autoregressive token generation with bit-exact Cody-Waite `RoPE` & live
    KV-cache append** ([AsIf/Optimizations/RoPE.lean](AsIf/Optimizations/RoPE.lean)):
    **0 / 33,280 bit diffs** (`tok=4050217ca0ebf835`, `K=6e41335a2ea4611c`,
    `V=868c1ccd8f8dcd32`, `h=76f5bb48cd7f2ddd`) and **32/32 identical generated
    tokens** across all 4 physical silicons (`13.66×` on Zen 5, `17.83×` on
    Apple M5 Pro ARM64, plus exact `16+16` checkpoint/resume equivalence),
    alongside formal IEEE-754 proofs of `argmax(softmax(z))` tie-flip
    counterexamples and antitone 2-class softmax / 2-expert MoE router lowering
    ([AsIf/Optimizations/SoftmaxArgmax.lean](AsIf/Optimizations/SoftmaxArgmax.lean)).

## Run

From a checkout with Nix flakes enabled:

```sh
nix develop --command make check replay
nix develop --command make cpu-all
```

Nix pins the toolchain, including Clang/LLVM 23.1.5 and SPIR-V Tools. Elan
downloads Lean 4.37.0 on first use. Inside the shell:

| Command | Evidence |
| --- | --- |
| `make check` | Lean and axiom audit, native CPU test, two ELF objects, SPIR-V validation, packed row and earlier experiments |
| `make replay` | Fresh kernel replay of `AsIf` with one thread |
| `make evidence` | Replay the [CPU study](benchmarks/README.md#first-cpu-study), including matched controls and regressions |
| `make x86-text` / `make scalar-isa` | Check object bytes / compare x86-64 register and flag effects with the Lean model |
| `make cpu-all` | Native scalar assembly versus the C oracle on all 2³² inputs |
| `make row-text packed-isa` | Match packed bytes and compare hardware register, mask and memory observations with decoded execution |
| `make packed packed-all` | AVX-512 BF16 candidate and relaxed-path checks, including all words |
| `make llama-build smol-fetch` then `make ggml-rows smol-check` | Optional pinned [ggml row and SmolLM2 inference tests](docs/llama.md) |
| `make matrix-check` | [Batch size, BF16 reductions and a greedy token change](docs/matrix.md) on the same pinned model |
| `make panel-isa` | [Compiled traversal](docs/x86.md#testing-the-compiled-traversal), argument offsets, lane stores and odd tails |
| `make matrix-ubsan matrix-sweep` | Guarded graph, reduction trees, NaN fallback and 36 sets of per-position logit comparisons |
| `make bench-matrix` | Verify the [tiled matrix paths and controls](benchmarks/matrix-plan.md) against sequential and batched inference |
| `make bench-tiles` | Check both layouts and the monitored driver for the [fixed-pitch inference study](benchmarks/tiles-plan.md) |
| `make bench-greedy` | [Greedy verification](docs/greedy.md), native and Lean decision checks, cache rollback, sanitized controls and both link layouts |
| `make retained-check retained-sanitize retained-swaps` | [Prefix transfers](docs/retained.md), snapshot controls, forced continuations and 33,020 individual cache substitutions |
| `make rejected rejected-sanitize rejected-isa rejected-sweep` | [Rejected guesses](docs/retained.md#a-rejected-guess-can-change-a-later-token), byte-level rollback and continuation at widths 1–128 |
| `make dot-isa tile-isa dot dot-text` | [Both decoded 4×2 BF16 dot tiles](docs/x86.md#660-byte-bf16-dot-tile), reduction order, hardware, and linked bytes |
| `make fixed fixed-isa fixed-ubsan fixed-replay` | [Fifteen fixed-pitch kernels](docs/x86.md#fixed-pitch-tiles), symbolic schedule checking, linked bytes, fresh replay and hardware |
| `make fixed-library` | Compare every fixed-pitch tile to compiled `ggml_vec_dot_bf16` and replay [whole-product equivalence](docs/x86.md#from-individual-tiles-to-whole-matrices) |
| `make ggml-dot` | Optional direct comparison with the pinned `ggml_vec_dot_bf16` |
| `make library-isa` | Check the loaded ggml symbol, replay the tile and matrix proofs and compare decoded row effects on hardware |
| `make merge-all` | [Removing the binary64 merge](docs/x86.md#removing-the-wide-merge), every binary32 left operand with two partners |
| `make plugin root-ir root-proof` | LLVM 23 plugin, IR fixtures and kernel-checked scalar comparisons |
| `make chain-ir chain-proof` | Check the `as-if-cuts` lowering for signed chains and all 16 comparison predicates |
| `make chain-native` | Execute the scalar chain filters and [isolate BF16 double rounding and flushing](docs/chains.md#what-the-machine-did) |
| `make divide-proof divide-isa divide-native` | [Quotient comparisons](docs/divide.md), integer and hardware oracles, scalar and vector fixtures |
| `make promote-isa promote-all` | [Runtime double thresholds](docs/divide.md#a-wider-runtime-threshold) for binary32 quotients, including every normal cutoff interval |
| `make difference-isa difference-all` | [Signed `x/(y-x)`](docs/difference.md) and six probes for every binary32 numerator |
| `make difference-native` | [Reflected LLVM subtraction and division fusion](docs/difference.md#llvm-experiment) and native execution |
| `make bench-quotient` | [Paired quotient filters](benchmarks/quotient-plan.md), disassembly, protected inputs and timing controls |
| `make iou-isa iou-all` | [Rounded intersection over union](docs/nms.md#one-guard-for-all-pairs) and both half-threshold boundary probes for every nonnegative finite binary32 intersection |
| `make detector-fetch` then `make detector-capture nms-original` | Optional [Faster R-CNN inputs and original torchvision CPU NMS](docs/nms.md) |
| `make nms-check detector-check` | [AVX-512 NMS](docs/nms.md#cpu-operator-experiments), guard pages, dispatcher controls and bytewise Faster R-CNN inference checks |
| `make bench-nms` | Validate all [operator timing inputs, policies and dispatch paths](benchmarks/nms-plan.md) on both layouts |
| `make odd-proof odd-shapes odd-native odd-isa` | Verify and execute [half and BF16 FMA lowering](docs/odd.md) on the reference AVX-512 target |
| `make bench-odd` | Check [independent vector FMA controls and timing inputs](benchmarks/odd-plan.md) |
| `make bfone-census bfone-census-ubsan` | Independently check the [BF16 error count](docs/bfone.md) and probe the correction at rounding boundaries |
| `make bfone-precision` | Recompute the [BF16 error counts](docs/bfone.md#how-much-precision-suffices) at all 238 precisions from 24 through 261 and check binary64 and binary128 FMA words |
| `make bfone-replay bfone-shapes bfone-native bfone-ubsan bfone-isa` | [One-FMA lowering](docs/bfone.md#llvm-lowering) in LLVM 23, including vectorized loops on v3 and Zen 5 |
| `make bench-bfone` | Verify both mapped layouts and all inputs for the [BF16 FMA study](benchmarks/bfone-plan.md) |
| `make bfloat-pack` | Isolate [changes to BF16 words in a load/insert/freeze/store](docs/odd.md#a-failure-after-correct-ir) |
| `make bfloat-load` | [BF16 vector load and integer freeze](docs/bfone.md#a-bf16-load-can-change-bits-even-with-an-integer-freeze), with and without InstCombine |
| `make fused-isa` | Compare exact Lean FMA and square-root models against x86 embedded rounding |
| `make root-native root-edges root-all` | Optional AVX-512 stock vs transformed loops, every binary32 boundary and radicand |
| `make rms-isa rms-all` | Compare integer cutoffs with Lean and hardware, sweep binary32 thresholds and divisors |
| `make ffmpeg-build speech-fetch` then `make -j2 ffmpeg-check` | Optional [RMS tests](docs/rms.md) on FFmpeg graphs and three speech excerpts |
| `make lowering` | Host Clang lowering in `build/row.ll` and `build/row.s`, packed-output checks |
| `make artifacts` | Disassembly and SHA-256 digests of the ELF text sections and SPIR-V module |
| `make readout-isa readout-bindings readout-certs` | [Readout selection equivalence](docs/readout.md), ELF SwiGLU + GGUF bindings, and fresh Lean certificates for all 74 score rows & 12 competing dot pairs |
| `make readout-check readout-team readout-sanitize` | Two-row readout counterexamples (`[xd`, `."l`), causal interventions, and multi-worker/layout/sanitizer controls |
| `make x86-isa` | Differentially validate the [unified x86-64 AVX-512 ISA model](docs/x86-isa.md) against Zen 5 hardware across 206 kernels |
| `make multiarch-text multiarch-codegen` | Pin proved AArch64 NEON & VLA RISC-V RVV 1.0 ELF `.text` bytes + verify LLVM 23 codegen across Hopper PTX, RDNA 3 AMDGCN, AArch64, and RISC-V ([docs/multi-arch.md](docs/multi-arch.md)) |
| `make gpu-hypot-soft` / `make gpu-hypot-bench` / `make gpu-hypot-isa` | Verify Vulkan `hypot < r` shaders on Lavapipe / benchmark streaming + 64-neighbor pairwise compute on physical AMD RDNA 2 GPU / pin live RADV ISA to `AsIf.GPU.AMDHypot.image` |
| `make gpu-cbrt-soft` / `make gpu-cbrt-all` / `make gpu-cbrt-bench` | Verify GPU pure-FP32 TwoProd+Halley `cbrtf_cr.spv` on Lavapipe / exhaustive all-$2^{32}$ sweep & benchmark on physical AMD RDNA 2 GPU |
| `make gpu-explog-soft` / `make gpu-explog-bench` | Verify GPU `explog` preimage elimination on Lavapipe / benchmark against AMD RDNA 2 hardware `Exp`/`Log` SFU |
| `make actgate-ir actgate-native` | LLVM 23 `as-if-actgate` FileCheck refusal controls and 35.6M-point Zen 5 differential test for exact `sigmoid`/`tanh`/`erf` gates ([docs/actgate.md](docs/actgate.md)) |
| `make llm-rmsnorm rmsnorm-text` / `make gpu-rmsnorm-soft gpu-rmsnorm` | Bit-exact 32-lane canonical RMSNorm, live ELF byte pins for both AVX-512 loops, Lavapipe & physical AMD RDNA 2 GPU ([docs/rmsnorm.md](docs/rmsnorm.md)) |
| `make llm-quantdot quantdot-text` / `make gpu-quantdot-soft gpu-quantdot` | Bit-exact `Q4_0 × Q8_0` linear layers, live ELF byte pin for `VPDPBUSD` loop, Lavapipe & physical AMD RDNA 2 GPU ([docs/quantdot.md](docs/quantdot.md)) |
| `make llm-transformer` / `make gpu-transformer-soft gpu-transformer` | Complete 8-stage bit-exact Llama-3 Transformer Layer + LM Head on Zen 5, Lavapipe & physical AMD RDNA 2 GPU ([docs/transformer.md](docs/transformer.md)) |
| `make llm-autoreg` / `make gpu-autoreg-soft gpu-autoreg` | 32-step autoregressive Llama-3 generation with bit-exact `RoPE` & live KV-cache append on Zen 5, Lavapipe & physical AMD RDNA 2 GPU ([docs/transformer.md](docs/transformer.md)) |
| `make llm-smol` / `make gpu-smol` | Real open-weights 30-layer SmolLM2-135M (`Q4_0`, 41-tok prompt + 24-tok English decode) bit-exact across AMD Zen 5 (**`9,128 tok/s`** 8T prefill / **`926.4 tok/s`** 8T decode / **`598.2 tok/s`** 1T decode — beating stock `llama.cpp` by `+34%–52%`!), AMD RDNA 2 Vulkan, Apple M5 Pro ARM64 (`4,024 tok/s` 8T prefill / `911.9 tok/s` 8T decode) & Metal 4 (`0 / 797,952` diffs; [docs/smol-4silicon.md](docs/smol-4silicon.md)) |
| `make cuda-ptx-check tpu-dryrun colab-check` | **Physical NVIDIA L4 (`sm_89`) & Tesla T4 (`sm_75`) CUDA 13.0 validation** (**0 / $2^{32}$** exhaustive `cbrtf_cr` & `cr_rsqrtf` errors vs 12.1%/21.6% in CUDA, **0 bit diffs** across all 16 canonical hashes, 0 approx PTX leaks, `482–576/576` cuBLAS `B=1` vs `B=64` drift) + `sm_90` NVPTX & TPU stdlib pre-validation ([docs/accelerators.md](docs/accelerators.md)) |
| `make test-discover rsqrt-cr` | 3-tier CEGIS algorithm discovery (`tools/discover.py`) + exhaustive all-$2^{32}$ pure-FP32 0-ULP `cr_rsqrtf` (**2.41×** vs `1/sqrtf`, **3.81×** vs FP64 on Zen 5; **9.47 Gelem/s** on Apple M5 Pro Metal 4; [docs/rsqrt-cr.md](docs/rsqrt-cr.md)) |
| `make llm-frontiers` | Formally verified OCP `MXFP4` (**15.7–16.9 GMAC/s**, `4.6×–8.9×`), tile-invariant `FP8 E4M3`, deterministic `MoE Top-K` routing, and order-invariant DDP AllReduce + 16-step `AdamW` across Zen 5 & Apple M5 Pro ([docs/frontiers.md](docs/frontiers.md)) |
| `make llm-sampling` | Formally verified deterministic non-greedy sampling (`Top-K`, `Min-P`, `Top-P` nucleus, Temperature + Philox-4x32-10 PRNG; Lean 1-ULP `Top-P` flip counterexample), bit-identical on dense-tie `V=49,152` (`5b6eb8503a54050c`) and real 30-layer SmolLM2-135M (`89fb68957522bb4c`) across AMD Zen 5 & Apple M5 Pro ([docs/sampling.md](docs/sampling.md)) |
| `make llm-layernorm layernorm-text` | Formally verified canonical 32-lane `LayerNorm` & `GroupNorm` with **raw-ELF AVX-512 proofs** for both Pass-1 sum (61 B) & Pass-2 centered-variance FMA (91 B) loops + 0-ULP `cr_rsqrtf` + Lean `E[x²]-E[x]²` catastrophic-cancellation proof; `0` diffs across Zen 5 (**14.98×** vs 2-pass) & Apple M5 Pro (**11.65×**; [docs/layernorm.md](docs/layernorm.md)) |
| `make llm-paged-attn` | Formally verified **PagedAttention & CoW Prefix Caching** (`B ∈ {4,8,16,32}`, scrambled physical pages, Split-KV drift proof); real 30-layer SmolLM2-135M `R=8` shared-prefix serving with **`0 / 393,216`** logit diffs across Zen 5 (**2.22×**, `62.5%` KV RAM saved) & Apple M5 Pro (**2.67×**; [docs/paged-attention.md](docs/paged-attention.md)) |
| `make math-core-cr rsqrt-ir rsqrt-native` | CEGIS-discovered **Zero-FP64, 0-ULP GPU Math Core** (`exp2f`, `log2f`, `sinf`, `cosf`, `tanhf`, `erff`, exact RoPE `sincos`): **`0 / 4,294,967,296`** errors per function (vs up to `29.4M` in glibc & `73.5%` in Metal 4 SFU), FTZ-immune on physical Apple M5 Pro Metal 4 GPU (`2.6–9.1 Gelem/s`), plus new LLVM 23 **`as-if-rsqrt`** pass (`0 / 25.77B` diffs; [docs/math-core-cr.md](docs/math-core-cr.md)) |
| `make explog-ir explog-native` / `make bench-explog` | LLVM 23 `as-if-explog` FileCheck refusal controls, 30.9M-point Zen 5 differential test, and paired-block benchmark harness ([docs/explog.md](docs/explog.md)) |
| `make hypot hypot-text` | Guard-page, Pythagorean tie, special-value and adversarial tests for [exact `hypot`](docs/hypot.md) + ELF/mapped byte pinning for all 6 proved AVX-512 routines |
| `make hypot-ir hypot-native` | LLVM 23 `as-if-hypot` FileCheck refusal controls and Zen 5 native differential tests (constant, runtime `r`, 3D `hypot3`) |
| `make bench-hypot` | Build both link layouts for the [hypot and 2D/3D spatial radius-query study](benchmarks/hypot-v2-plan.md) |
| `make cbrt cbrt-all` | Quick / exhaustive all-$2^{32}$ binary32 tests for [pure-FP32 AVX-512 TwoProd+Halley `cbrtf`](docs/cbrt.md) |
| `make cbrt-ir cbrt-native` | LLVM 23 `as-if-cbrt` FileCheck refusal controls and 4.9M-point Zen 5 differential test against exact integer midpoints |
| `make bench-cbrt` | Build both link layouts for the [cbrt study](benchmarks/cbrt-plan.md) |
| `make gpu-soft` | Linux software Vulkan test through Mesa lavapipe |
| `make gpu` | Linux hardware test through the configured Vulkan driver; refuses CPU devices |
| `make gpu-amd` / `make gpu-isa` | Pinned RADV hardware test / native instruction dump in `build/bf16-amd.dis` |
| `make shader-check` | [SPIR-V interpreter](docs/gpu.md), generated proof, mutation controls and independent kernel replay |
| `make gpu-capture` / `make gpu-all` | [RADV export and same-process re-import](docs/gpu.md#what-runs), descriptor checks, both programs and optional exhaustive hardware sweep |
| `make gpu-evidence` | [Offline replay](docs/gpu.md#exhaustive-hardware-result) of both 16 GiB streams, the dispatch records and the retained RADV certificate |
| `make exhaustive` | Earlier ImageMagick divisor-257 C experiment, a separate workload |

The reference host is x86-64 Linux. ARM64 can also run `make cpu cpu-all`
with Clang and GNU Make. Cross-assembly alone never counts as hardware execution.
CI uses software Vulkan; run hardware tests separately.

## Develop

Use colocated Jujutsu (`jj git init --colocate` once in a fresh Git clone).
On `z` use `~/code/as-if`. Read [AGENTS.md](AGENTS.md) for build and workspace
guidelines. `make agents` checks CLI and model availability without launching
workers. See the [benchmark protocol](benchmarks/README.md)
and [earlier image quantization evidence](docs/evidence.md).

The repository builds independently of any private research checkout.
