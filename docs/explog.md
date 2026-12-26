# Exponential and logarithm thresholds as comparisons of the input

`expf(x) > 0.5f` asks for one bit. If the rounded function is monotone, the
answer is a comparison of `x` with a stored word.
[`as-if-explog`](../llvm/ExpLog.h) applies this to `exp`, `exp2`, `log` and
`log2` in binary32 and binary64.

The rewrite assumes correctly rounded library functions. A general system
library does not promise that, so the pass requires the project's
[math contract](compiler-audit.md) or an explicit experimental flag. The
timings below assume the contract for glibc and check that outputs agree on
the measured inputs only.

## What Lean proves

[`MonotoneCompare.lean`](../AsIf/Optimizations/MonotoneCompare.lean) works
with any function on encodings that satisfies `MonoSpec`: it returns NaN
below a stated lowest rank and is monotone and not NaN from there up. The
format is a parameter.

- `mono_ordLt_iff`, `mono_ordLe_iff`, `mono_ordGt_iff` and `mono_ordGe_iff`
  turn each ordered comparison into a rank interval for `x`. The last two
  need a threshold that is not NaN.
- `total_ordLt_single_fcmp` gives one comparison for a function defined on
  [-∞, +∞], such as `exp`.
- `any_ordGt_single_fcmp` and `any_ordGe_single_fcmp` give one comparison for
  `>` and `>=` even when negative inputs return NaN, as for `log`.
- `nonneg_ordLt_two_fcmp` needs two comparisons for `log(x) < c`, because
  negative inputs must stay false.

The single-comparison forms also assume that the cut lies in the ordered
range. For `log(x) < 1` a bare upper cut would accept `x = −1`. The
domain check must reject that input because the logarithm is unordered.
The results in this module assume `MonoSpec`. Applying them to a particular
library requires establishing its behavior over the domain, including
zeros and NaNs. A [name or purity attribute](compiler-audit.md#calls-recognized-by-name)
alone supplies no numerical guarantee.

## How the pass finds a cut

It searches the ordered encodings with double-double arithmetic and declines
a threshold when a boundary point is within 2⁻⁷⁵ relative distance of a
rounding midpoint. The error bounds are argued in the source, not proved. It
also declines strict FP, fast-math flags, `nobuiltin`, flushed subnormals,
multiple uses, variable thresholds and scalable vectors.

`make explog-native` compares the compiled functions with MPFR on 30,928,625
sampled comparisons and finds no mismatch. The sample covers boundary
neighborhoods, special values and a stride through binary32. `make explog-ir`
checks the emitted IR and [the refusals](../tests/llvm/explog.ll).

## CPU timings

Host: Ryzen 9 9950X, one pinned core, strict floating point, 60 comparisons
and 1,800 paired blocks over two link layouts and three seeds. Each range
spans those runs. The [plan](../benchmarks/explog-plan.md) fixed the
protocol, and `python3 -B benchmarks/explog_evidence.py --show` prints the
table from [the archive](../benchmarks/evidence/explog.tar.gz). Times are
ns per element.

| Loop and length | Baseline | Baseline time | Rewritten | Ratio |
|---|---|---:|---:|---:|
| `expf(x) > 0.5f`, 4,096 | Clang 23 with scalar `expf` | 1.2035–1.2066 | 0.0155–0.0164 | 73.4–77.9 |
| | AVX-512 `libmvec` | 0.1396–0.1401 | 0.0138–0.0166 | 8.4–10.2 |
| `logf(x) > -1.0f`, 4,096 | Clang 23 with scalar `logf` | 1.3509–1.3608 | 0.0161–0.0178 | 76.2–84.5 |
| | AVX-512 `libmvec` | 0.7075–0.7149 | 0.0161 | 43.8–44.6 |
| `expf(x) > 0.5f`, 65,536 | Clang 23 with scalar `expf` | 1.2028–1.2068 | 0.0239–0.0258 | 46.7–50.5 |
| `exp(x) > 0.5`, 4,096 | Clang 23 with scalar `exp` | 2.0664–2.0689 | 0.0258–0.0288 | 71.7–80.1 |
| | AVX-512 `libmvec` | 0.8109–0.8121 | 0.0251–0.0293 | 27.7–32.4 |
| `log(x) > -1.0`, 4,096 | Clang 23 with scalar `log` | 2.1459–2.1991 | 0.0263–0.0290 | 75.4–83.6 |
| | AVX-512 `libmvec` | 1.1520–1.2019 | 0.0267–0.0291 | 39.5–44.7 |
| `exp(x) > 0.5`, 65,536 | Clang 23 with scalar `exp` | 2.0656–2.0668 | 0.0426–0.0433 | 47.7–48.5 |

These loops do nothing except the comparison, so the ratios are an upper end
for this rewrite. The baselines compute the whole function. The logarithm
inputs span [-0.25, 2.25] and include negative values. Their effect on
`libmvec` was not measured separately, so those rows do not represent
positive inputs.

No archived timing exists for the Vulkan version of these loops.
[Its driver](../tests/kernels/vulkan_explog.c) checks output words and was
[found to accept a shader that wrote nothing](verification-tiers.md#detector-failures-and-controls)
before its checks were strengthened.
