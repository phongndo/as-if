# A binary32 math core without binary64

[Independent audit](math-audit.md) · [Run guide](running.md#independent-math-reference) · [Claim register](claim-register.md)

[`math_core_cr.h`](../kernels/x86_64/math_core_cr.h) computes 100 unary
functions with binary32 and integer arithmetic only. The target is correct
rounding to nearest, ties to even. The [interval ledgers](../tests/oracle/evidence/full/index.tsv)
cover all 2³² inputs for each function across multiple x86-64 builds.
No mismatches remained. A [separate comparison](math-audit.md#do-the-results-transfer-to-one-candidate-build)
checked the outputs against a single candidate build. The
[Lean theorems](math-core-lean.md) concern definitions generated from
the C source, subject to the input conditions of each theorem.

## Contract

- **Interface.** `static inline float as_if_<name>_cr(float x)`, plus
  `as_if_sincosf_cr`. Header-only C11. It calls `fmaf`, `sqrtf`, `rintf`,
  `floorf` and `fabsf`, and no other math function. No expression has type
  `double`.
- **Machine.** A fused `fmaf` and 32- and 64-bit integers. Compile without
  fast-math and with `-ffp-contract=off`.
- **Environment.** Round-to-nearest-even and gradual underflow, on entry and
  throughout.
- **Special values.** On a NaN input the required result is a quiet NaN.
  Some paths propagate the argument. Others return a constant. The
  [word experiment](nan-messages.md) measures sign and payload separately
  under a stronger contract. Values at infinities, poles and signed zeros
  follow [the reference conventions](../tests/oracle/domain.h).
- **Not covered.** Exception flags, `errno`, traps, and every other rounding
  mode.

The environment is a real precondition. Two spot checks on z show how it
fails. With flush-to-zero set, `trigammaf(7f617698)` returns 0 instead of
`00245586`. Rounding upward, `expf(1d41222d)` returns `3f800000`, while the
upward result is `3f800001`.

## Method

Line references are to the scalar header.

- **Double-word arithmetic.** Values are unevaluated sums of two binary32
  numbers. `asif_df_2sum`, `asif_df_fast2sum` and the FMA product
  `asif_df_2prod` are the classical error-free transformations. The
  double-word operations built from them are approximate.
- **Reduction.** Exponentials split the exponent and a 64-entry table index
  (`asif_exp2_df_core`). Logarithms use a 64-interval table. Trigonometric
  functions subtract a three-part π/2 below magnitude `47000000` and use an
  integer Payne–Hanek reduction from there (`asif_mc_payne_hanek`).
- **Final rounding.** `asif_mc_rto_add3` forms a sum with round-to-odd before
  the last rounding, following Boldo and Melquiond. Where a subnormal result
  must be scaled, `asif_mc_scale_df_pow2` rounds the pair once in integers.
  [Pair scaling](pair-scaling.md) gives the counterexamples that required it.
- **Hard inputs.** Some inputs lie too close to a rounding boundary for the
  double-word result. Their answers are stored in 92 `ASIF_HARD_*` tables with
  2,703 pairs, 21,624 bytes before filters. Two hashes into a small Bloom
  filter skip the table search for most inputs. A filter can cause a needless
  search but cannot hide a stored key.
  [`filters.py`](../tests/oracle/filters.py) checks every pair and filter.

The tables patch specific inputs. For the remaining inputs, distinguish
the exhaustive tests of particular builds from the proofs about the
translated definitions. Changing a coefficient,
an operation order or a compiler flag can create a hard input that no table
contains.

## The cube-root shift

The [old scalar implementation](../tools/math32_history.py) converted
to unsigned **after** shifting. For `cbrtf(0.5f)` the exponent calculation
sets `q = 49`. The expression `(uint32_t)((q - 50) << 23)` first shifts
signed −1. That is undefined under [C11 section 6.5.7 paragraph 4](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf#page=113).
The same issue arises at every nonzero magnitude below one. It covers
$2(\texttt{0x3f800000}-1)=2{,}130{,}706{,}430$ input words. The
[exponent count](../tests/oracle/cbrt_shift.py) checks the integer
quotient for each possible exponent, including subnormals.

The [corrected expression](../kernels/x86_64/math_core_cr.h) `((uint32_t)(q - 50) << 23)` does unsigned
arithmetic. The [Metal implementation](../kernels/metal/asif_math_core_cr.metal)
also converts first. The earlier [Lean translation](math-core-lean.md)
already computed this modular result, which explains why a proof of
the translated function missed the C defect. The [typed calculation](checked-cbrt.md)
retains both observations and asks the kernel to classify the two
spellings for every input.

`make oracle-cbrt-shift` on Linux x86-64 reconstitutes the old header
[from the exact edit](../tools/math32_history.py). It requires the
old diagnostic at `0.5f` and no shift diagnostic on the corrected
code. It checks both ends of exponent intervals, 1,108 words in all,
by cubing exact rounding midpoints. A one-bit change to each answer
must fail. The sanitizer probes use `-fno-wrapv` to keep the diagnostic
visible. A separate build with the ledger flags reproduces the exact
[old candidate object](../tests/oracle/evidence/revisions/builds.json).
This transfers the measured outputs for that object while leaving other
compiler versions and flags open.

## Evidence for the scalar code

| Evidence | Covers | Limit |
|---|---|---|
| [Interval ledgers](../tests/oracle/evidence/full/index.tsv) | 100 functions, 2³² inputs each, zero wrong, zero unresolved | Clang 23.1.5, `-O2 -mfma -ffp-contract=off -fno-fast-math -fno-lto`, on z |
| [Build transfer](math-audit.md#do-the-results-transfer-to-one-candidate-build) | Raw outputs of the ledgered objects equal those of the `be97eb62` build on all 100 × 2³² inputs | Same flags and host. The [shift correction](#the-cube-root-shift) reproduced that candidate object byte for byte |
| [Direct word comparison](scalar-words.md) | The diagnostic build and mapped x86 image agreed with the scalar candidate on every word of all 100 unary functions and both `sincosf` outputs. Also tested coincident destinations. | The reader checks archived counts and sums. No conclusion about uninstrumented C hazards or other builds. |
| [CORE-MATH comparison](../tests/oracle/core_math.py) | 36 shared functions, 2³² inputs each, zero mismatches | Nearest rounding only. Not run by CI |
| [Second reference](../tests/oracle/evidence/second-full.json) | The other 64 functions, 2³² inputs each, zero mismatches, zero undecided | Written in this project. Margins are measured, not proved |
| [Lean proofs](math-core-lean.md) | Definitions generated from the C source for all 100 functions | Input domains and exceptional cases depend on the theorem. Applying these proofs to C assumes the translation is faithful |
| [Fixed regressions](math-audit.md#which-failures-the-regression-job-actually-exercises) | 188 rows over all 100 functions, including each hard input found by a full sweep | A sample |

**Ledgers.** The reference encloses each exact value with FLINT/Arb and
converts both endpoints to binary32 with MPFR. It raises the precision from 96
up to 3,072 bits until they agree. The ledgers span nine source revisions,
which is why the transfer check exists. `make oracle-coverage` checks the
archives. It does not repeat the sweeps.

**CORE-MATH.** This is the only check whose reference was written outside this
project. The run on 2026-12-21 used CORE-MATH revision `df4d068f`, Clang
23.1.5 and `-O3 -march=x86-64-v3 -ffp-contract=off -fno-fast-math`. It
compares NaNs by class and requires ours to be quiet. A planted wrong result
must be caught first. The [log](../tests/oracle/evidence/core-math.txt) is
archived. CORE-MATH is not included here. To repeat the run:

```sh
python3 -B tests/oracle/core_math.py PATH_TO_CORE_MATH
```

For `--function rsqrtf` the [comparison driver](../tests/oracle/core_math.py)
calls `as_if_rsqrtf_cr` in the scalar math core. Its result cannot be
transferred to the [separate scalar and AVX-512 kernels](rsqrt-cr.md#which-implementations-were-checked)
in `rsqrt_cr.h`.

**Second reference.** The pinned CORE-MATH comparison leaves 64 functions.
A [separate calculation](math-audit.md#a-second-reference-for-the-other-64-functions)
uses other identities, a combination of MPFR and integer arithmetic and
blocks of approximations with empirical margins. CI repeats the fixed
corpus, planted errors and missing-work controls. It reads the archived
full sweep.

`make math-core-cr` is a quicker test against the host's binary64 library with
substitutions for known double-rounding cases. It is a proxy, not a reference.

## Other ports

Matching source does not carry a result from one port to another.

| Port | Contents | What checks it |
|---|---|---|
| [AVX-512](../kernels/x86_64/math_core_avx512.h) | 100 functions, 16 lanes. Difficult lanes call the scalar code | [A full sweep](../tests/oracle/evidence/avx512-full.json): all 100 functions equal the scalar code on all 2³² inputs, for one Clang 23.1.5 build on Zen 5. CI rejects a source change without a new sweep. It runs the fixed rows and 99,264 panel elements when the runner has AVX-512 |
| [NEON](../kernels/aarch64/math_core_neon.h) | 100 functions, 4 lanes | [A full sweep](../tests/oracle/evidence/ports-full.json) on an M5 Pro checked consecutive groups against Arm scalar code. A [separate test](nan-messages.md#m5-pro) compared every word in every lane |
| [Metal](../kernels/metal/asif_math_core_cr.metal) | 100 functions | All 2³² results per function match the normalized x86-64 digest on M5 Pro in safe math mode. [Raw comparisons](nan-messages.md#m5-pro) preserve the differences |
| Scalar header [compiled for CUDA](../tests/colab/math_core.cu) | 100 functions | The same record, on a T4 with `--fmad=false --ftz=false --prec-div=true --prec-sqrt=true` |
| [CUDA kernels](../kernels/cuda/asif_math_sci_cuda.cu) | exp2, log2, sin, cos, tanh, erf, sincos, rsqrt | CI regenerates the source, checks its stored pairs and runs its scaling helper on the host. The current source has no recorded run on a GPU |
| [SPIR-V](../kernels/vulkan/cbrtf_cr.spvasm) | cbrt | `make gpu-cbrt-soft` on a software Vulkan driver |
| [JAX](../kernels/tpu/binary32_jax.py) | A subset, with three hard-input tables | [Small-angle sine](tiny-sinpi.md#executable-check) on CPU |

**Digests.** The [port reader](../tests/oracle/ports_record.py) compares a
64-bit sum over all input and result pairs for each function, counting
quiet NaNs as one class. A single difference after this normalization
changes the [sum](../tests/oracle/neon_sweep.c). Multiple differences
can cancel. NEON separately checks each vector lane against the Arm
scalar build. The [controls](../tests/oracle/evidence/ports-full.json)
include changed digests on each port and a NEON lane error with the
scalar digest intact. The `atanhf` control records four NEON differences
and changed digests on Metal and CUDA. The x86-64 control rows cover
`softsignf` and `eluf`, including a signaling NaN injected on both
sides. The [reader](../tests/oracle/ports_record.py) predicts the
single-word digest changes from the replaced summands. It checks
the recorded coefficient fault separately. `make oracle-coverage`
checks the recorded sources and results offline.

The [word study](nan-messages.md) asks a stronger question. Reconstruct
the exact CPU result from a GPU word and a fixed-width message. An
input NaN and a domain error can give the same GPU word. Whether
the CPU can tell them apart determines the cost.

## What Lean proves

For example, [`rsqrtf_correct`](../real/AsIfReal/Rsqrt.lean) proves nearest
rounding of the translated scalar inverse root for positive finite words.
`rsqrtf_special` handles the other inputs separately. See the
[per-function statements](math-core-lean.md) for their domains and the
[machine proofs](machine-code.md) for specific linked images. Three
other kinds of result have narrower scope.

- **Stored answers.** [NaturalTables](../AsIf/Optimizations/NaturalTables.lean),
  [BaseTwoTables](../AsIf/Optimizations/BaseTwoTables.lean),
  [GaussianTables](../AsIf/Optimizations/GaussianTables.lean) and
  [TailTables](../AsIf/Optimizations/TailTables.lean) prove that listed table
  entries are the correctly rounded values, for functions defined by rational
  series. [TailFMA](math-tails.md#one-fma-for-two-gaussian-log-tails) proves
  two whole tail branches in the arithmetic model.
- **Conditional glue.** [SimdBloomGuard](../AsIf/Optimizations/SimdBloomGuard.lean)
  proves that a two-hash filter has no false negatives and that patching lanes
  is correct if the fast path is correct everywhere else. Testing a build
  does not discharge that premise in Lean. In [MathCoreCR](../AsIf/Optimizations/MathCoreCR.lean),
  `applyHardTable_exact` has the same form, and the Payne–Hanek alignment
  lemma is a bound on exponents. It mentions neither the π words nor `x`.
- **Order templates.** [CompareTemplates](../AsIf/Optimizations/CompareTemplates.lean)
  proves order facts about integer keys. Using `mono_lt_iff` requires
  monotonicity and the values on both sides of the cut. In the guarded
  lemmas `none` denotes an unordered result. `lower_guard_needed` shows
  why the input just below the domain can defeat a bare upper cut.
  These facts alone establish neither the rounding of a named function
  nor the search in a compiler pass. The modules for sigmoid, softplus,
  the normal CDF, exp2m1 and log2p1 also prove how a few specific inputs round.

The LLVM passes that rewrite comparisons of these functions are a separate
subject with separate preconditions. See the [compiler audit](compiler-audit.md).

## Functions

All 100 have a complete interval ledger and a full comparison with a second
reference. Names are given without the `as_if_` prefix and `_cr` suffix.

**Also compared with CORE-MATH (36).** acosf acoshf acospif asinf asinhf
asinpif atanf atanhf atanpif cbrtf cosf coshf cospif erff erfcf expf exp10f
exp10m1f exp2f exp2m1f expm1f lgammaf logf log10f log10p1f log1pf log2f
log2p1f rsqrtf sinf sinhf sinpif tanf tanhf tanpif tgammaf

**Also compared with MPFR through other identities (64).**

- Activations: sigmoidf siluf geluf gelu_tanhf softplusf invsoftplusf
  logsigmoidf mishf softsignf eluf seluf sigmoid_derivf tanh_derivf
- Error function and distributions: erfcxf erfinvf erfcinvf logerfcf dawsnf
  normcdff normcdfinvf logndtrf norm_pdf_f log_norm_pdf_f cauchy_cdff
  cauchy_pdff log_cauchy_pdff laplace_cdff gumbel_cdff logitf cloglogf
  invcloglogf
- Bessel: j0f j1f y0f y1f i0f i1f i0ef i1ef k0f k1f k0ef k1ef
- Gamma and integrals: digammaf trigammaf e1f e1ef lambert_w0f
- Algebraic and composite: rcbrtf rsqrt1pf sqrt1pm1f hypot1f lorentz_gammaf
  sincf exprelf exp_neg_sqf log1mexpf logcoshf coshm1f sechf log1p_div_xf
  tanh_over_xf atan_over_xf sinh_over_xf

## Speed

Avoiding binary64 is a portability choice, for devices without it. On a CPU
with binary64 it costs time. The only archived timing of this core is for
`expf`, over 4,096 values on one Ryzen 9 9950X core
([study](vector-exp.md#measured-throughput)).

| Implementation | ns/value | Correctly rounded |
|---|---:|---|
| `as_if_expf_avx512`, 16 lanes | 2.047–2.523 | yes |
| CORE-MATH, scalar | 1.199–1.642 | yes |
| glibc vector `exp` in binary64, narrowed | 0.386–0.405 | yes, on all binary32 inputs of that build |
| `rn8x8`, this repository's binary64 kernel | 0.210–0.219 | yes |
| glibc vector `expf`, 16 lanes | 0.140–0.145 | no |

The vector core was slower than scalar CORE-MATH here, and 9.738 to 11.561
times slower than `rn8x8`. Use it where binary64 is missing or where identical
results across devices matter more than speed. Earlier speedups and device
throughputs on this page had no archive and are withdrawn.

## Prior work

Correct rounding of these functions is not new.
[CORE-MATH](https://core-math.gitlabpages.inria.fr/) provides binary32
functions checked exhaustively in all rounding modes, and glibc has adopted
several of them. [RLIBM-32](https://arxiv.org/abs/2104.04043) generates
correctly rounded polynomials from rounding intervals.
[Anderson and colleagues](https://arxiv.org/abs/2605.15547) describe correctly
rounded SIMD libraries. [SLEEF](https://sleef.org/) offers vector functions
with stated ULP bounds instead of correct rounding, which is usually the
better trade for throughput. Error-free transformations, Payne–Hanek reduction
and round-to-odd are all established techniques.

What this core adds is a binary32-only implementation of a wider list of
functions. We make no priority claim.

## Counterexamples

Words are hexadecimal. `make build/oracle` in the `.#oracle` shell builds the
reference, and `./build/oracle sigmoidf 34c00000` replays one row. Every
correct word below was recomputed that way.

### Rounding twice

Even a correctly rounded binary64 function gives the wrong binary32 result on
these inputs when its result is narrowed. So `(float)f((double)x)` is not a
valid reference for correct rounding.

| Function | Input | Correct | Through binary64 |
|---|---|---|---|
| exp2f | `3b429d37` | `3f804385` | `3f804384` |
| logf | `3c413d3a` | `c08e158f` | `c08e1590` |
| log1pf | `35400003` | `353fffff` | `353ffffe` |
| log10f | `0efeee7a` | `c1e99d23` | `c1e99d22` |
| sinf | `46199998` | `beb1fa5d` | `beb1fa5e` |
| cosf | `5f18b878` | `3f7f14bb` | `3f7f14bc` |
| acosf | `328885a3` | `3fc90fdb` | `3fc90fda` |
| atanf | `3d8d6b23` | `3d8d31c3` | `3d8d31c2` |
| sinhf | `3a1285ff` | `3a1285ff` | `3a128600` |
| tgammaf | `27de86a9` | `57134133` | `57134134` |
| erfcinvf | `34247c90` | `406d873f` | `406d873e` |
| sigmoidf | `34c00000` | `3f000001` | `3f000002` |
| normcdff | `33a06c99` | `3f000001` | `3f000000` |
| softplusf | `39ea41d0` | `3f3180bd` | `3f3180bc` |
| j1f | `00000003` | `00000001` | `00000002` |
| geluf | `00000001` | `00000001` | `00000000` |

### Evaluation order

These are different. The correctly rounded binary64 value narrows correctly,
but one particular binary64 formula does not reach it.

- `mishf(b3a00000)` is `b33fffff`. `x*(w/(w+2))` gives `b3400000`, and
  `(x*w)/(w+2)` is right. The [audit](math-audit.md#which-compositions-actually-double-round)
  checks both graphs with MPFR.
- `geluf(c13ced3a)` is `8c882138`. `0.5*x*erfc(-x*M_SQRT1_2)` with glibc 2.44
  gives `8c882137`.
- `coshm1f(30800000)` is `21000000`. `cosh(x)-1` in binary64 gives 0.
- `cauchy_cdff(dd000000)` is `2122f983`. `0.5+atan(x)/π` in binary64 gives 0.
- `log1p_div_xf(24800000)` is `3f800000`. `log(1+x)/x` in binary64 gives 0.

### Errors found in this core and repaired

The version at `75a79f76` was described as free of errors. It was not. Its
tests used binary64 proxies and samples.

- An independent sample found [51 mismatches in 181,510 cases](math-audit.md#clm-025-correct-rounding-on-the-inherited-scalar-implementation).
- [Seven tail ranges](math-tails.md) held 16,403,370 wrong results. Asymptotic
  leading terms were treated as exact. For example `logndtrf(cb000800)` is
  `d6001001`, and `e1ef(4c0005a9)` is `32fff4ae`.
- Full sweeps then found hard inputs missing from the tables: two for
  [exp2](exp2-rounding.md), five for
  [log](math-audit.md#five-missed-natural-logarithm-boundaries), one magnitude
  for [sin](math-audit.md#a-missed-sine-midpoint), two for
  [cos](math-audit.md#two-missed-cosine-midpoints), one for
  [atan](math-audit.md#an-arctangent-counterexample) and one for
  [erfcinv](math-audit.md#a-tail-midpoint-in-inverse-erfc).
- `erfcxf` needs a correction well past 2¹⁶. `1/(√π·x)` rounded once gives
  `3710693b` at `478004e0`, where the answer is `3710693a`, and it still fails
  at `4a911a74`.
- Extending the interior `exprelf` path from −30 to −34 fixed six inputs and
  broke `c2069913`, whose answer is `3cf37373`.

### Metal and subnormals

Observed on the M5 Pro without a tracked log. `precise::divide(1, x)` flushed
subnormal quotients to zero in safe math mode, for instance at `7e800001`,
where the quotient is `007fffff`. Multiplying a subnormal input by 2²⁴ also
flushed. The Metal source therefore normalizes with integer operations.
