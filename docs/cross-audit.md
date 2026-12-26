# Where cross-CPU equivalence stops

Lean relates the x86, NEON and RVV leaves lane by lane, under stated
hypotheses. Those theorems fix one order of operations. They do not make
arbitrary calls to the three leaves interchangeable. NaN bits can differ, and
a RISC-V call may process fewer elements than another valid implementation.

The [word probe](../tests/cross/dot2.c) runs the original assembly. The recorded words are
for a [Ryzen 9950X](../tests/cross/zen5.words), an
[Apple M5 Pro](../tests/cross/m5.words) and
[emulated RV64GCV](../tests/cross/rvv.words). See the
[run guide](running.md#cross-cpu-probes). No physical RISC-V result exists.
A broader QEMU test [compares 41 entry points per target with scalar C](multi-arch.md#execution-under-qemu).
It compares NaNs by class, so the differing NaN words below can pass.
[TwoSum](addition-errors.md) has a related counterexample with finite inputs.

## Which bits agree in a compensated dot?

Each probe takes one step from `s = c = +0`. The table shows the results as
hexadecimal binary32 words. The initial MXCSR, FPCR and FCSR were `1f80`, `0`
and `0`. Traps and sticky flags were not compared.

| `a × b` | Ryzen `s' c'` | M5 `s' c'` | QEMU RVV `s' c'` |
|---|---|---|---|
| `3f800001 × 3f800001` | `3f800002 28800000` | same | same |
| `00000001 × 3f000000` | `00000000 00000000` | same | same |
| `7f7fffff × 40000000` | `7f800000 ffc00000` | `7f800000 7fc00000` | `7f800000 7fc00000` |
| `7fc01234 × 3f800000` | `7fc01234 7fc01234` | `7fc01234 ffc01234` | `7fc00000 7fc00000` |

* Equal words do not make the decomposition exact. The second product is
  exactly 2⁻¹⁵⁰, and both it and its residual round to zero. No sum of
  binary32 words has this value, since each is a multiple of 2⁻¹⁴⁹.
* Finite operands do not suffice for equal words. In the third row the
  product overflows and TwoSum subtracts infinity from infinity.
  [`three_isa_dot2_equiv`](../AsIf/RISCV/EFTDot2RVV.lean) excludes this. It
  assumes that the four inputs and nine intermediate results are finite.
* [`rvv_dot2_eq_neon_dot2`](../AsIf/RISCV/EFTDot2RVV.lean) holds by
  definition, because [both models](../AsIf/AArch64/ISA.lean) return
  `7fc00000` for every arithmetic NaN. The fourth row shows that this does
  not describe an Arm CPU in its default state. Arm propagates an operand NaN
  when [FPCR.DN, bit 25](https://documentation-service.arm.com/static/64a3e7fcdf6cd61d528c478f#page=191)
  is clear. The [RISC-V F extension](https://docs.riscv.org/reference/isa/v20260120/unpriv/f-st-ext.html)
  specifies a canonical NaN.

## Which lanes exist?

The [RVV specification §30.1.6.3](https://docs.riscv.org/reference/isa/v20260120/unpriv/v-st-ext.html#constraints-on-setting-vl)
permits any deterministic choice from `ceil(n/2)` through `m` for
`m < n < 2m`, where `m` is VLMAX. Below or at `m` the answer is `n`.
At or above `2m` it is `m`. The [Lean step](../AsIf/RISCV/ISA.lean)
uses the longest choice. [The test](../tests/cross/vl.c) runs the first
[RMSNorm pass](../kernels/riscv/rmsnorm_rvv.S) for every request through
twice VLMAX and inspects `vl` and all stores. QEMU 11.1.2 gives different
valid lengths with `rvv_vl_half_avl` off and on.

| VLEN | VLMAX at e32,m1 | request | off | on |
|---:|---:|---:|---:|---:|
| 128 | 4 | 5 | 4 | 3 |
| 256 | 8 | 9 | 8 | 5 |
| 512 | 16 | 17 | 16 | 9 |

A single-step leaf that returns nothing does not tell its caller how many
elements it processed. A caller can keep the request at or below VLMAX or
independently obtain the length for the same request and VLMAX on the same
implementation.
The norm comparison returns the processed length. Its caller must advance by
that value and ignore padding bits in the last mask byte.

The model leaves other obligations to the caller: mapped addresses that do not
wrap, disjoint outputs, enabled vector state, `vstart = 0`, valid NaN boxing
of scalars, and the ABI. Rounding to nearest even is an explicit hypothesis of
the model state. The [list of what each model omits](multi-arch.md#what-the-vector-models-assume)
applies to all leaves.

## Transferring the proofs to a legal length

[`VectorLength.lean`](../AsIf/RISCV/VectorLength.lean) treats the length as
any choice within the architectural bounds.

- `capacity`: consider a leaf that starts with `vsetvli` at e32,m1 and never
  sets the length again. Running it at a legal length `k` gives the same
  state as running the original model on a machine whose capacity is `k`,
  with the real capacity restored afterwards.
- `fitted`: when the request is at most VLMAX, the original model applies
  directly.
- `squares`, `dot2` and `hypot` use this to restate three decoded leaves for
  every legal length. The first two give the stored words and the memory left
  unchanged. `hypot` proves that `a0` returns `k` and that each of the first
  `k` answers with a clear ambiguity bit is the rounded comparison, under
  the bounds on the stored cut.
- `squares_difference` proves the 128-bit row of the table: for a request of
  5, two legal lengths leave different words in the fourth lane.

There is a second route for functions that return two words per lane.
[`PairExecution.lift`](../AsIf/Optimizations/PairExecution.lean) uses
`capacity` with disjoint output ranges for the chosen length. The `rvv`
theorems for [TwoSum](../AsIf/Optimizations/TwoSumExecution.lean) and
[TwoProd](../AsIf/Optimizations/TwoProdExecution.lean) use it to cover
every legal length. Neither function reports the length it selected.

The QEMU runs do not extend those theorems to other leaves. We reproduced
[a false pass](multi-arch.md#four-changes-the-old-driver-missed) by
returning one after computing all active masks. The current
[norm probe](../tests/cross/leaves.c) reports the lengths for comparison
with a [host prediction](../tests/cross/vl_policy.py). The separate
[`vl.c` experiment](../tests/cross/vl.c) checks lengths and stores for
the first RMSNorm pass. The [policy study](vector-policy.md) asks how
many length responses suffice if the configuration is hidden.
