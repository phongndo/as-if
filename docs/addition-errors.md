# When TwoSum loses a finite error

The unconditional exact-error descriptions on the three inherited
assembly leaves are **refuted**. This is a known failure mechanism.
[Boldo, Graillat and Muller, §6, Theorem 6.2 and the example on page 4:13](https://www-pequan.lip6.fr/~graillat/papers/a4-boldo.pdf#page=13)
give the largest-operand restriction and the same first example.
Their Algorithm 4 subtracts its *second* operand from the sum. The
[local instruction order](../kernels/x86_64/eft_twosum.S) subtracts
the first. The roles of their inputs are therefore reversed here.

Use binary32 round-to-nearest ties-to-even, gradual underflow and
nontrapping arithmetic. Only the final words are observed. Write
s = RN(a+b), v = RN(s−a), p = RN(s−v), then
r = RN(RN(a−p)+RN(b−v)). Let Ω be the largest finite number and
δ = 2¹⁰⁴ its ulp. At a = −1.5δ, b = Ω we get s = Ω−δ, a finite
value. The next exact difference is Ω + δ/2, right at the overflow
threshold. Now v = +∞, p = −∞ and r adds opposite infinities.

| Device or emulator | a | b | s | r | r after swapping |
|---|---|---|---|---|---|
| Ryzen 9 9950X, AVX-512 | f3c00000 | 7f7fffff | 7f7ffffe | ffc00000 | f3000000 |
| M5 Pro, NEON | f3c00000 | 7f7fffff | 7f7ffffe | 7fc00000 | f3000000 |
| QEMU 11.1.2, RV64GCV | f3c00000 | 7f7fffff | 7f7ffffe | 7fc00000 | f3000000 |

This example disproves unconditional equality of output **bits** across
the physical CPUs even with only finite inputs and a finite high result.
A deterministic choice of NaN in a model can conceal the sign difference.
The [probe](../tests/cross/twosum.c) prints both operand orders for this
case. Swapping changes which operand is subtracted from the high sum.
The high word stays fixed and the residual becomes the representable
`−δ/2`. Checking only the high word would miss the failure.

## A family of failures

For n = 2²³ take b = Ω = (2n−1)δ and a = −(4i+3)δ/2 for
0 ≤ i < n/2−1, or negate both. The coefficient 4i+3 fits exactly
in 24 bits. For the positive b orientation the exact sum is a
half step below (2n−2−2i)δ. This is an even-significand value strictly
above the start of the top binade. It is selected by nearest-even.
In every case s−a therefore hits the overflow threshold. At the next
index i = n/2−1 the exact sum is already representable in the previous
binade. That case is a negative control.

[The assembly test](../tests/cross/twosum.c) checked every member,
both signs, both operand orders and the controls at `75a79f76` assembly
semantics. All 8,388,606 forward orders gave a quiet NaN error. In
all swapped orders the signed error was exactly the required half
step. Both controls had exact sums and zero errors. The same tests
passed on the two CPUs and all six emulated configurations in the
[cross-CPU replay](running.md#cross-cpu-probes). No physical RISC-V
execution is inferred. For forward errors the test checks the exponent
and quiet bit with mask `0x7fc00000`. It prints the raw words for `i = 0`
but does not require one NaN sign or payload across the family.
The following proof establishes completeness.

## Are there other finite-sum failures?

**No, for this binary32 order under nearest-even with gradual underflow.**
The [coverage and distinctness theorems](../AsIf/Float/TwoSumFamily.lean)
give a bijective enumeration by indices 0 through 8,388,605. They work
over exact signed integer multiples of the least subnormal. This identifies
the two zeros, but neither operand is zero in any failure. The enumeration
checks representability of both inputs and finiteness of the first sum.
It characterizes overflow of the next subtraction without enumerating
2⁶⁴ pairs. The [remaining steps](../AsIf/Float/TwoSum.lean) cannot overflow
if those two operations have finite results.

Here is the key restriction. With e = s − (a+b), the exact argument of
the second operation is b+e. Since |b| ≤ Ω and |e| ≤ δ/2, reaching
the overflow threshold requires equality in both bounds with matching
signs. [The formal criterion](../AsIf/Float/TwoSumOverflow.lean)
is necessary and sufficient. Reflect both inputs to take b positive.
Equality in the error bound requires the spacing immediately **below**
s to be δ. At the start of the top binade that spacing is only δ/2.
Every admissible s is therefore an even significand strictly inside
the binade. Solving a = s−Ω−δ/2 gives exactly the family above.

## Why all later operations are exact

* [Representability](../AsIf/Float/AddError.lean) follows from
  two facts. The initial error is no larger in magnitude than the
  smaller operand, since the larger one is itself a candidate.
  When |s| is at least the smaller magnitude the error is a multiple
  of that operand's spacing. Otherwise the error is a multiple of
  s's spacing while at most half that spacing, so it is zero.
* [FastTwoSum](../AsIf/Float/FastTwoSum.lean) applies for |a| ≥ |b|.
  For |s| ≥ |a| use |s| ≤ 2|a|, the common sign and divisibility
  by a's spacing. For |b| < |s| < |a| the magnitude of s−a is at
  most |b| plus half of s's spacing. It fits on the lattice of s.
  Thus v is exact and b−v is the representable error already proved.
* For |a| ≤ |b| and |s| ≥ |a|, apply FastTwoSum to s and −a.
  It gives p = s−v exactly, and a−p is the negation of that addition's
  error. Also |b−v| ≤ 2|e| ≤ |b|/2 for at least three bits of
  precision, so Sterbenz gives exact subtraction. In the remaining
  cancellation case the first sum is exact. The sum of the two
  recovered parts is itself the representable error.

The exact-transform algorithms and their general overflow hazard are
known techniques and results. The checked enumeration and comparison
to the particular assembly invocations are separate contributions.
Priority of the exact classification is unresolved. The result
concerns a single addition. It does not imply that a compensated
reduction rounds correctly or that arbitrarily permuted terms agree.

## From input bits to stored words

[Lane](../AsIf/Float/Lane.lean) proves that the bit-vector read,
sign toggle, exact addition, squared-unit rescaling, nearest-even
write and pack operations implement the signed grid interpretation.
[LaneTwoSum](../AsIf/Float/LaneTwoSum.lean) identifies the exceptional
family directly from the decoded input words and proves ordinary error
recovery. It also proves ordered FastTwoSum for any finite high sum
with the larger magnitude first.

[TwoSumExecution](../AsIf/Optimizations/TwoSumExecution.lean) composes
the lane result with the three instruction models. On **finite input
words with a finite rounded sum**, it derives a disjunction by input,
with no other arithmetic assumptions. Outside the exceptional family
the stored high and low words are finite, their integer values sum
exactly to the input sum, and the three lane formulas agree bitwise.
Inside the family the stored residual is `ffc00000` in the x86 model
and `7fc00000` in both other models. The sign of an exact zero is
retained for bit comparisons but ignored by the integer-value identity.

* `avx512` uses the x86 permission, return and frame model. The two
  output ranges must be disjoint from one another and the return
  slot. The proof covers 16 lanes, with both inputs loaded first.
* `neon` uses four-lane chunks and explicit 64-bit bounds and
  separation from input and other output ranges. It retains the
  register and memory frame in the inherited loop theorem.
* `rvv` uses the [legal length model](cross-audit.md), a single
  e32,m1 step and nonoverlapping output ranges of 4·VL bytes each.
  It covers the active prefix and states the memory frame for that
  choice. The leaf does not return VL. The natural-number memory
  model does not establish physical address validity or page access.

On z, the [byte comparison](../tools/check_text.py) found the 64-byte
x86, 56-byte AArch64 and 46-byte RVV functions equal to the Lean
constants in the respective objects. It also checked the x86 linked
test and its mapped bytes. The measured data above are separate
execution checks. The proof does not validate the hardware decoder,
operating system, rounding mode setup or flags. The exceptional
results also explain why the original per-lane equality theorem
explicitly required a finite first subtraction.

## A shorter AVX-512DQ alternative

[This implementation](../kernels/x86_64/eft_twosum_abs.S) launches the
sum and two magnitude comparisons independently. The sign comes from
the selected operand. Intel's
[SDM tables 5-21 to 5-23](https://cdrdv2-public.intel.com/835748/252046-sdm-change-document.pdf#page=1444)
matter here. With equal magnitude and opposite signs, MAX_ABS gives the
positive number, MIN_ABS the negative number, even for zero. Taking
the sign of the first source, or using the same tie winner in both
instructions, could turn cancellation into a sum of like signs.

[The proof](../AsIf/Optimizations/AbsTwoSum.lean) derives a permutation
and ordering from [the lane model](../AsIf/X86/ISA/FloatOps.lean).
This lets the proof reuse the original sum and recover an exact error
by subtracting twice. For every finite pair with finite nearest-even
sum the two stored words add up to the exact input sum, including
the entire overflow family above. This is a value identity. For
example, adding 1 and −0 stores an error of −0. The [operational
theorem](../AsIf/X86/AbsTwoSum.lean) specifies both words. The
[common return argument](../AsIf/X86/PairKernel.lean) separates the
two output blocks from one another and the return slot. It permits
overlap with either original input.

On the Ryzen 9 9950X with gradual underflow and masked exceptions,
the object and mapped symbol matched the modeled 60 bytes (SHA-256
`fecb8755db4d33d3c96b7996f03aa0eb8754044522ecd8bb4519a567a7e73c73`).
The [family test](../tests/cross/twosum.c) recovered the exact
nonzero residual for all 8,388,606 pairs in either order. A separate
[test](../tests/kernels/eft_twosum_abs.c) checks VRANGEPS on signed
ties and special values, then uses exact binary64 sums when the exponent
gap allows it and a midpoint separation argument otherwise. Both
output words matched for 1,040,503 in-domain lanes, including 63
negative zero errors. This sample does not cover all binary32 pairs.

This is an application of sorted FastTwoSum. [Panchekha](https://pavpanchekha.com/blog/fast-two-sum.html)
already proposes an independent sum and branchless SIMD ordering.
The comparison here uses two selected-sign instructions available on
AVX-512DQ. It saves one vector arithmetic or comparison instruction
versus the original six and four bytes in this leaf. These are static
observations. They do not establish a throughput gain.
