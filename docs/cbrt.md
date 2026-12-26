# Cube root: a vector kernel and a comparison rewrite

[Run guide](running.md#arithmetic-and-compiler-passes) · [Timing plan](../benchmarks/cbrt-plan.md) · [Compiler audit](compiler-audit.md)

This study has three separate parts: a Lean definition of correctly rounded
cube root with exact comparison thresholds, an LLVM pass that uses those
thresholds, and an AVX-512 `cbrtf` kernel. The proofs cover the definition and
the thresholds. The pass and the kernel are tested.

All parts assume round-to-nearest-even and gradual underflow.

## Accuracy of the installed libraries

Measured on z with glibc 2.44, on the 4,096 random inputs of the
[archived trial](../benchmarks/evidence/cbrt.tar.gz):

- `libmvec` `_ZGVeN16v_cbrtf` returned a different word from the correctly
  rounded one on 1,389 inputs. It does not promise correct rounding.
- Scalar `cbrt(double)` was incorrectly rounded on 2,080 inputs.

Scalar `cbrt` also misses an exact cube and is not monotone. `cbrt(27.0)`
returns `0x1.8000000000001p+1`, one step above 3. At `0x1.b00000000000dp+4` it
returns `0x1.8000000000004p+1`, less than its result one input lower,
`0x1.8000000000005p+1`.

## What Lean proves

[`AsIf/Float/Cbrt.lean`](../AsIf/Float/Cbrt.lean) defines the rounded cube root
for any binary format by comparing integers with cubed midpoints.

- `no_tie`: no input has a cube root exactly halfway between two adjacent
  values of the format.
- `mag_correct`, `mag_mono`, `mag_optimal`: the magnitude is the nearest value,
  and rounding is monotone.
- `mag_lt_inf`: a finite input never overflows.

[`CbrtCompare.lean`](../AsIf/Optimizations/CbrtCompare.lean) proves that each
ordered comparison `cbrt(x) < c`, `<=`, `>` or `>=` equals one comparison of `x`
with a computed threshold. The theorems cover every bit pattern of `x`,
including NaN, infinities and signed zeros, and positive, zero and negative `c`.

These are statements about the definition. They do not verify the C++ pass,
the C kernel or any library.

## The LLVM pass

[`as-if-cbrt`](../llvm/Cbrt.h) computes the threshold in 256-bit integers and
replaces the call and comparison with one `fcmp`. It handles `cbrtf` and `cbrt`
with constant thresholds.

**Precondition.** The call must be correctly rounded. For a named library
call the [shared check](../llvm/MathContract.h) requires
`"as-if-math"="rne-v1"` on the call or declaration, or the module-wide
`-as-if-assume-math-contract` assertion for unmarked calls. The producer
must justify this [contract](compiler-audit.md#opt-in-boundary-for-numerical-calls).
For example, `cbrt(27.0) > 3` is true with the glibc 2.44 result above.
For correctly rounded cube root it is false. Applying the assertion to
that call would change the predicate.

`make cbrt-ir` checks accepted and refused IR. `make cbrt-native` compares
4,903,750 results with exact integer midpoints. This is a sample. The binary64
reference has no exhaustive counterpart.

## The AVX-512 kernel

[`as_if_cbrtf_row`](../kernels/x86_64/cbrt.h) processes 16 binary32 lanes
without binary64 or division:

1. Test all lanes for zeros, subnormals, infinities and NaNs with one compare.
2. Split the biased exponent as `e + 2 = 3q + r` by an integer multiply and
   shift. This leaves `X = 2^r · z` in [1, 8), exactly.
3. Approximate `z^(1/3)` with a degree-6 polynomial and scale it by a
   permutation from three constants.
4. Compute the residual `y³ − X` with FMA product errors.
5. Apply one cubic Halley correction, using `vrcp14ps` and a Newton step for
   the reciprocal. A first-order step alone was not enough.
6. Restore the sign and exponent with integer operations.

Blocks with a special lane and the last `n mod 16` elements use a scalar path,
which does use binary64.

**Evidence.** `make cbrt-all` runs all 2³² inputs through the row function in
one long array and compares each word with an
[exact integer midpoint check](../tests/kernels/cbrt.c). `make cbrt` samples
short and odd lengths. The scalar path is therefore swept on subnormal and
special blocks and only sampled on ordinary tail elements. No Lean theorem
covers this kernel or its machine code.

This is a different program from `as_if_cbrtf_cr` in the
[math core](math-core-cr.md).

## Timing

The [plan](../benchmarks/cbrt-plan.md) was fixed before measurement at
`ba4367d0` on one Ryzen 9 9950X core. There were 54 comparisons, from two link
layouts and three seeds, with 1,620 paired blocks. Outputs had to match within
each pair. Ranges span the separate medians.

```sh
python3 -B benchmarks/cbrt_evidence.py --show
```

| Workload | Baseline ns/value | Candidate ns/value | Paired ratio |
|---|---:|---:|---:|
| Scalar CORE-MATH `cr_cbrtf` vs kernel, 4,096 | 2.2898–2.3308 | 0.1888–0.1892 | 12.13–12.34 |
| Scalar glibc `cbrtf` vs kernel, 4,096 | 2.4348–2.4871 | 0.1888–0.1891 | 12.89–13.17 |
| Scalar CORE-MATH vs kernel, 65,536 | 2.3149–2.3329 | 0.1890–0.1892 | 12.25–12.36 |
| Scalar CORE-MATH vs kernel, 4,194,304 | 2.3147–2.3208 | 0.1941–0.1952 | 11.88–11.95 |
| `cbrtf(x) < 2`, 4,096 | 2.5772–2.6183 | 0.0148–0.0171 | 151.17–177.19 |
| `cbrtf(x) < 2`, 65,536 | 2.6015–2.6178 | 0.0241–0.0243 | 106.92–108.03 |
| `cbrtf(x) < -1.5`, 4,096 | 2.5787–2.6207 | 0.0148–0.0172 | 149.62–176.84 |
| `cbrt(x) < 3`, 4,096 | 6.5292–6.5431 | 0.0255–0.0283 | 230.61–256.49 |
| `cbrt(x) < 3`, 65,536 | 6.5380–6.5412 | 0.0410–0.0448 | 145.82–159.41 |

Read these ratios with their baselines:

- The kernel rows compare 16 lanes with a scalar call. `libmvec` took
  0.1206 ns/value on the same inputs, faster than this kernel, with the
  rounding errors above.
- The comparison rows remove a scalar library call and leave a loop that
  vectorizes. They describe a loop that does nothing else, not an
  application.

Running the pass on 256 copies of a three-function module took a median of
0.60 ms, against 0.10 ms for an empty pass
([archive](../benchmarks/evidence/passes-hypot.json.gz)).

## Prior work

[CORE-MATH](https://core-math.gitlabpages.inria.fr/) already provides correctly
rounded `cbrtf` and `cbrt`. Halley iteration, FMA residuals and monotone
threshold replacement are known techniques.
