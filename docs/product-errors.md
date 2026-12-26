# When the product error underflows

**Refuted as stated.** At inherited revision `75a79f76`, the
[AVX-512](../kernels/x86_64/eft_twoprod.S),
[NEON](../kernels/aarch64/eft_twoprod_neon.S) and
[RVV](../kernels/riscv/eft_twoprod_rvv.S) comments promise the exact
product error. The corresponding Lean leaves specify rounded operations.
The inherited introductory list in `AsIf/Float/EFT.lean` also names
a theorem `twoProd_exact` that is absent from that revision.

Let both inputs have bits `20000001`, i.e. (1 + 2⁻²³) 2⁻⁶³. Their
product is (1 + 2⁻²²) 2⁻¹²⁶ + 2⁻¹⁷². Even with gradual underflow, a
binary32 FMA must round the last term to zero. Both operands and the
rounded high product are **normal**. Every sum of finite binary32
numbers lies on the 2⁻¹⁴⁹ lattice, so adding more binary32 terms at the
same scale cannot recover this product.

| First input | Second input | Stored product | Stored error | Exact error of high word |
|---|---|---|---|---|
| `20000001` | `20000001` | `00800002` | `00000000` | 2⁻¹⁷² |
| `20000001` | `2b000001` | `0b800002` | `00000000` | 2⁻¹⁵⁰ |
| `20000001` | `2b800001` | `0c000002` | `00000001` | 2⁻¹⁴⁹ |

## Execution evidence

The [reproducer](../tests/cross/twoprod.c) uses only these three
unchanged assembly sources from the baseline. It checks every pair
of possible significand trailing-zero counts on one normal mantissa
per count, all four signs, four first exponents and all normal second
exponents. For finite products, binary64 represents the exact input
product and the exact difference from the high word. It compares both
stored words against that independent reference. It separately checks
the hypothesis that the real residual is exact precisely when the
sum of the unbiased exponents and the two trailing-zero counts is at
least −103.

The probe checks the high word first, skips the residual if the product
overflows, and otherwise compares the low word with the **rounded**
binary64 residual. It then tests equality with the exact residual as a
separate condition. Thus the first row above passes the instruction check
and fails exact error recovery. This failure needs no intermediate
overflow, unlike the [TwoSum example](addition-errors.md).

The [observations](../tests/cross/twoprod.words) agree on the Ryzen 9
9950X and M5 Pro, and under QEMU 11.1.2 for RV64GCV with VLEN 128, 256
and 512, both VL policies. The probes used round-to-nearest ties-to-even
with gradual underflow. Of 2,195,704 finite rounded products, 444,656
lost part of the error, including 27,600 with normal high word. No
result contradicted the hypothesis. This is a targeted sample,
unsuitable for estimating the frequency of failures in applications.
See the [cross-CPU replay](running.md#cross-cpu-probes).

This is a known limitation of error-free transformations.
[Ogita, Rump and Oishi, §3](https://www.tuhh.de/ti3/paper/rump/OgRuOi05.pdf#page=8)
distinguish the non-underflow case, analyze underflow in the split
product, and give the two-operation FMA variant. A bound for their
split algorithm cannot simply be assigned to the FMA kernel.

## Exactness, optimality and ties

Let η = 2⁻ᑫ be the least subnormal, D = 2ᑫ and let A, B, P and E
denote the signed integer coefficients of the two inputs and the two
stored words, in units of η. The real product is AB η². Suppose each
input fits the format, and the nearest-even product P is finite.
Evaluate E with **one** correctly rounded fused multiply-subtract,
including gradual underflow. Then

* E is finite.
* The real expansion (P + E) η equals the product **if and only if**
  D divides AB.
* Otherwise its absolute error is at most η/2. This bound is attained
  by the second row above. At equality P + E is even.
* No integer multiple of η has smaller error. In particular, no sum
  of finitely many finite words at the original scale does better.
  A wider accumulator, a different scale or an exact integer product
  can retain information this expansion loses.

For two nonzero normal binary32 inputs with unbiased exponents u, v
and integer significands M, N (24 bits including the leading bit),
the criterion reduces to
`u + v + trailingZeros(M) + trailingZeros(N) ≥ −103`.
Indeed the product is MN times 2 to the power u + v − 46. Using an
effective exponent of −126 and omitting the hidden bit gives the
same test for nonzero subnormals. Zero products are exact. This
integer formulation identifies the two zero encodings. Flags,
NaN payloads and products rounding to infinity are outside it.

### How the proof works

[ProdError](../AsIf/Float/ProdError.lean) uses integer arithmetic in
units of η². With n fraction patterns per exponent, the product has
magnitude at most (2n − 1)² times a power of two T, and is divisible
by T. Write R = AB − DP. If the rounded product has spacing one,
|R| ≤ D/2. Otherwise its magnitude is at least n times its spacing
S, and 2|R| ≤ DS. Combining nDS ≤ D|P| ≤ |AB| + |R| with the product
bound gives |R| ≤ (2n − 1)T. Also T divides R. When DS is divisible
by T this follows by subtraction. In the opposite case DS divides
both terms and the half-spacing bound forces R = 0.

If T ≥ D the short integer significand fits after rescaling. If
T < D it is at most D/2, so |R| < nD. [TwoProd](../AsIf/Float/TwoProd.lean)
derives the half-unit bound and the equivalence by comparing against
an arbitrary integer multiple of D. [ProdEven](../AsIf/Float/ProdEven.lean)
resolves ties. An odd high coefficient requires unit spacing. The
low coefficient is then zero and the original rounding handles the
tie. With an even high coefficient it suffices to check the residual
rounding. These lemmas quantify over the repository's integer
`Format` and its nearest-even grid.

[Flocq's mult_error_FLT](https://flocq.gitlabpages.inria.fr/flocq/html/Flocq.Prop.Mult_error.html)
already proves representability under a sufficient lower bound on
product magnitude, which specializes to 2⁻¹⁰² for binary32. Its radix
and rounding setting is more general. Here the divisibility test
also handles smaller products and the theorem specifies the best
recoverable value even when exactness fails. Novelty of this
formulation remains unresolved.

## Stored words and model limits

[LaneTwoProd](../AsIf/Float/LaneTwoProd.lean) proves the coefficient
identities for the binary32 reader, writer, product and sign-flipped
fused residual. [TwoProdExecution](../AsIf/Optimizations/TwoProdExecution.lean)
then derives `ProductResult` for every active output lane from the
modeled memory and input bits. Its domain computes the finite-product
test from the mathematical product. Its `sharp` lemma checks both
sides of the halfway example at the bit level.

The [shared memory contracts](../AsIf/Optimizations/PairExecution.lean)
retain different hypotheses. AVX-512 requires read and write permissions,
separate outputs and a disjoint return slot. NEON requires disjoint
input and output ranges and nonwrapping postincrements. RVV covers
every legal active length and disjoint output blocks in an unbounded
memory model. It does not establish allocation bounds for a caller.
The byte comparisons matched the 46-byte AVX-512 object and mapped
function, the 44-byte cross-assembled NEON function and the 34-byte
cross-assembled RVV function. These checks do not prove the model
itself, or show that the Mac Mach-O executable has the same bytes.
