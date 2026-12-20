# Where cross-CPU equivalence stops

CLM-024 at `75a79f767b7779d53a85dfc01bfbd352a951f669` is **overstated**.
The pointwise equalities relate specific functions of bit vectors under
their stated hypotheses. They are useful because they fix an operation
order. They do not equate arbitrary calls across these ABIs. We used
the original assembly for the [probes](../tests/cross) and kept the words
for [Ryzen 9950X](../tests/cross/zen5.words), [Apple M5 Pro](../tests/cross/m5.words)
and [RV64GCV emulation](../tests/cross/rvv.words). See the [run guide](running.md#cross-cpu-probes).
No physical RISC-V result is available.

See also [a finite-input TwoSum counterexample](addition-errors.md) with
a finite high result but different physical NaN signs.

## Which bits agree in a compensated dot?

One step per lane from `s = c = +0`, same input repeated across the vector.
AVX-512 and NEON take one chunk, RVV takes four active elements. The first
record is MXCSR, FPCR or FCSR respectively, then each row gives `a b s' c'`
as hexadecimal binary32 words. Initial state was `1f80`, `0`, `0`.
No control register was written. This tests results, not equality of traps
or sticky flags.

| `a × b` | Ryzen `s' c'` | M5 `s' c'` | QEMU RVV `s' c'` |
|---|---|---|---|
| `3f800001 × 3f800001` | `3f800002 28800000` | same | same |
| `00000001 × 3f000000` | `00000000 00000000` | same | same |
| `7f7fffff × 40000000` | `7f800000 ffc00000` | `7f800000 7fc00000` | `7f800000 7fc00000` |
| `7fc01234 × 3f800000` | `7fc01234 7fc01234` | `7fc01234 ffc01234` | `7fc00000 7fc00000` |

* Even agreement with all-finite intermediates does not guarantee exact
  decomposition. The second product is exactly 2⁻¹⁵⁰. Both it and its
  residual round to zero. No finite sum of binary32 words can represent
  this value since every addend is an integer multiple of 2⁻¹⁴⁹.
* Finite operands are insufficient for bit identity. In the third row the
  product overflows and TwoSum encounters infinity minus infinity.
  [`three_isa_dot2_equiv`](../AsIf/RISCV/EFTDot2RVV.lean) requires
  finiteness of the product, its residual and several sums and differences.
  This observation does not falsify that theorem.
* [`rvv_dot2_eq_neon_dot2`](../AsIf/RISCV/EFTDot2RVV.lean) is by
  definitional equality. [`Fused.read`](../AsIf/Float/Fused.lean) drops
  payloads and [both models](../AsIf/AArch64/ISA.lean) choose `7fc00000`
  in arithmetic. The fourth row refutes a transfer to these hardware
  settings. Apple executes a sign flip on the rounded product before FMA.
  Arm documents [FPCR.DN, bit 25](https://documentation-service.arm.com/static/64a3e7fcdf6cd61d528c478f#page=191)
  as selecting propagation when clear. The [RISC-V F extension](https://docs.riscv.org/reference/isa/v20260120/unpriv/f-st-ext.html)
  specifies a canonical arithmetic NaN. The recorded signaling and
  multiple-NaN cases further separate the tested behaviors.

## Which lanes exist?

The [RVV specification §30.1.6.3](https://docs.riscv.org/reference/isa/v20260120/unpriv/v-st-ext.html)
permits any deterministic choice from `ceil(n/2)` through `m` for
`m < n < 2m`, where `m` is VLMAX. Below or at `m` the answer is `n`.
At or above `2m` it is `m`. The [Lean step](../AsIf/RISCV/ISA.lean)
uses the maximal choice. [RMSNorm pass 1](../kernels/riscv/rmsnorm_rvv.S)
claimed this exact length. [The test](../tests/cross/vl.c) sets each
input to 1, each accumulator to 0, and inspects both `vl` and all stores
for every request through twice VLMAX. QEMU 11.1.2 produced these
**different valid results** with `rvv_vl_half_avl` off and on.

| VLEN | VLMAX at e32,m1 | request | off | on |
|---:|---:|---:|---:|---:|
| 128 | 4 | 5 | 4 | 3 |
| 256 | 8 | 9 | 8 | 5 |
| 512 | 16 | 17 | 16 | 9 |

The void single-step APIs must cap the request at VLMAX if the caller
expects every element to be written. Dot2 already documents that restriction.
The norm predicate returns the processed length. Its caller must advance
by that value and ignore padding bits in the last mask byte.

Separate obligations remain for nonwrapping mapped addresses, disjoint
outputs and any aliasing across iterations, ABI entry and return, enabled
vector state, supported SEW/LMUL, `vstart = 0`, valid scalar NaN boxing,
gradual underflow and round-to-nearest ties-to-even. The RVV model has
separate mask and value banks, total memory, unbounded lane functions,
no fault transitions and no accrued exception state. A byte check plus
an equality in this model cannot by itself discharge those obligations.

## Transferring the proofs to a legal length

[`VectorLength.lean`](../AsIf/RISCV/VectorLength.lean) treats length
selection as one nondeterministic choice subject to the architectural
bounds. The `capacity` theorem proves a simulation for any e32,m1
`vsetvli` with a nonzero source register followed by instructions that
never reconfigure VL. Evaluate the old program at capacity `k` and restore
the original capacity afterwards. Every legal `k` is at most the request,
and no subsequent instruction can observe the substituted capacity.
The proof checks that property by cases over the instruction set and
induction over the suffix. At `k = 0` the substituted zero is a logical
device, never a hardware assumption.

`dot2` transfers both stores and the frame. `hypot` proves that register
a0 returns `k` and all first `k` mask answers with a clear ambiguity bit
agree with the rounded predicate under the original guard bounds.
`squares_difference` derives the two distinct fourth words of the 128-bit
probe by applying the decoded RMSNorm theorem twice. This step advances
the instruction-model argument only. The model limitations above remain.
