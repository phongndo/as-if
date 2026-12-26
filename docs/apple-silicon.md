# Apple M5 Pro: CPU and Metal checks

The [raw word comparison](nan-messages.md#m5-pro) covers every input of
the [binary32 math core](math-core-cr.md), first by disagreement counts
and then by an explicit prediction of which NaN bits change. It tests
four NEON placements per input and compares Metal directly with the
Arm scalar build. The [offline reader](../tests/oracle/apple_direct.py)
validates retained batches and control cases.

For the separate [softmax study](softmax-metal.md), the repository keeps
two sets of NEON and Metal traces, denominator digests and full-domain
gap classifications. Those records include disagreements.

The additional drivers below run the NEON and Metal kernels on an Apple M5 Pro and fail on a
wrong word. The checkout keeps no run log for them, so the text below states
what each driver checks. Confirming a result needs a rerun. The
[compensated-dot words](../tests/cross/m5.words) from that machine are
tracked and discussed in [the cross-CPU audit](cross-audit.md). The
[math audit](math-audit.md) describes separate replays of the math core.

No archived timing exists for the kernels on this page.

## Build

Apple Clang with `-O3 -fno-fast-math -ffp-contract=off`. Metal shaders are
compiled with `MTLMathModeSafe` and
`MTLMathFloatingPointFunctionsPrecise`. Metal has no binary64 type, so every
shader uses binary32 and integers.

## NEON

[`arm64_hypot.c`](../tests/kernels/arm64_hypot.c) checks:

- the 80 mapped bytes of `as_if_hypotf_lt_block4` against the literal in
  [`AsIf.AArch64.HypotBlock`](../AsIf/AArch64/HypotBlock.lean);
- `hypotf(x, y) < r` on adversarial pairs for an even and an odd radius
  word, plus subnormal and near-overflow radii, against an exact integer
  comparison;
- the single comparisons for `expf`, `logf`, `exp` and `log` against the
  system library, within 2,048 words of each boundary and on special values;
- with `--cbrt-all`, the NEON `cbrtf` on all 2³² words against the scalar
  kernel.

The cube root refines its reciprocal with a fused residual,
`inv + inv * (1 - d * inv)`. An earlier version used two `vrecpsq_f32`
steps and missed some results by one ULP. That sweep was not archived.

[`bf16.S`](../kernels/aarch64/bf16.S) is enumerated over all binary32 words
by `make cpu-all` on an Arm host.

The guarded two-FMA `hypotf` test falls back to binary64 near the circle,
so its cost depends on how many points lie there. The
[x86 measurements](hypot-results.md) show that dependence.

## Metal

[`metal_asif.m`](../tests/kernels/metal_asif.m) dispatches
[`asif_metal.metal`](../kernels/metal/asif_metal.metal) and compares on the
host. It covers adversarial `hypotf` pairs, 65,536 rows of iterated
`expf` and `logf` comparisons and, with `--cbrt-all`, FP32 to BF16 and
`cbrtf` on all 2³² words. The host counts mismatches for the native
alternatives as well, without requiring them to be zero.

An unarchived sweep found that Metal's own `bfloat(float)` conversion
returned signed zero for every word in `±[0x00008001, 0x007fffff]`. Those
16,711,678 subnormal inputs round to nonzero BF16 subnormals. It also
changed NaN payloads. The project shader uses integer bias-shift rounding
instead, whose specification is proved in [BF16](bf16.md).

## Limits

The byte comparison connects the NEON leaf to its Lean literal. The metal
compiler produces undocumented machine code inside the driver, so no Metal
result here is tied to a verified instruction sequence. The evidence for
Metal is proofs about source formulas plus execution of the shader.
See [multi-architecture coverage](multi-arch.md) for the CPU instruction
model and its rounding-mode assumption.
