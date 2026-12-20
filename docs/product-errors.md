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
