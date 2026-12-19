# General Monotone Preimages and `as-if-explog`

## General Monotone Preimage Theorem

[AsIf/Optimizations/MonotoneCompare.lean](../AsIf/Optimizations/MonotoneCompare.lean)
proves a single, function- and ISA-independent theorem (`MonoSpec`) covering
**any** correctly-rounded monotone IEEE-754 function on any binary format
(`binary16`, `bfloat16`, `binary32`, `binary64`):

- **Total monotone functions (`dMin = 1`, domain `[-∞, +∞]`)**: `exp`, `exp2`,
  `expm1`, `cbrt`, `tanh`, `sinh`, `atan`, `erf`, `sigmoid`. Every ordered or
  unordered comparison `F(x) <cmp> c` collapses to exact rank cuts on `x`
  (`mono_ordLt_iff`, `mono_ordLe_iff`, `mono_ordGt_iff`, `mono_ordGe_iff`,
  `total_ordLt_single_fcmp`).
- **Nonnegative-domain monotone functions (`dMin = zero f`, domain `[+0, +∞]`,
  returning NaN for `x < 0`)**: `log`, `log2`, `log10`, `sqrt`.
  - `F(x) > c` and `F(x) >= c` collapse to **one single `fcmp`**
    (`any_ordGt_single_fcmp`, `any_ordGe_single_fcmp`), because `x > cut ≥ 0`
    automatically excludes negative `x` and NaN.
  - `F(x) < c` and `F(x) <= c` collapse to **two `fcmp`s**
    (`nonneg_ordLt_two_fcmp`: `x >= 0.0 && x <= cut`), preserving IEEE-754 NaN
    semantics on negative inputs.

## LLVM 23 Pass (`as-if-explog`)

[llvm/ExpLog.h](../llvm/ExpLog.h) implements `as-if-explog` for scalar
`expf`/`exp`/`exp2f`/`exp2`/`logf`/`log`/`log2f`/`log2` (and matching LLVM
intrinsics) under strict IEEE-754 (`-fno-fast-math -ffp-contract=off`):

- **Certified 106-bit double-double cut finder**: binary-searches the exact
  IEEE-754 ordered rank using self-contained 106-bit range-reduced `ddExp`,
  `ddExp2`, `ddLog`, `ddLog2` (plus a dedicated `expm1` near-`1.0` cancellation
  path resolving the 109-bit binary64 boundary at `exp(-2^-54)`).
- **Strict refusal on uncertainty**: refuses any threshold where a boundary
  point lies within `2^-75` relative separation of an exact rounding midpoint,
  plus standard LLVM refusal controls (`StrictFP`, `errno`, `nobuiltin`,
  fast-math flags, non-IEEE denormals, multi-use, runtime thresholds, `!fpmath`,
  scalable vectors — verified in [tests/llvm/explog.ll](../tests/llvm/explog.ll)).

## Verification & Zen 5 Results

- **Native differential verification (`make explog-native`)**:
  **30,904,586** native Zen 5 comparisons across `expf`, `exp2f`, `logf`,
  `log2f`, `exp`, `exp2`, `log`, `log2` (including `±5,000` ULP sweeps around
  every cut boundary, underflow to `0.0f`, overflow to `+Inf`, negative inputs
  to `log`, `±0`, subnormals, `±Inf`, `qNaN`, `sNaN`, and a 2.1M-point stride
  across binary32) matched the independent 80-bit `long double` oracle with
  **0 mismatches**.
- **Zen 5 benchmark (`benchmarks/explog_bench.c`, CPU 11, `N = 4096`, strict
  `-fno-fast-math -ffp-contract=off -fno-math-errno`, bit-exact verified)**:

| Loop | Stock Clang 23 (`ns/el`) | AVX-512 `libmvec` (`ns/el`) | `as-if-explog` (`ns/el`) | vs Stock | vs `libmvec` |
|---|---:|---:|---:|---:|---:|
| `expf(x) > 0.5f` | 1.1977 | 0.1432 | **0.0457** | **26.2×** | **3.1×** |
| `logf(x) > -1.0f` | 1.3097 | 0.1502 | **0.0457** | **28.6×** | **3.3×** |
| `exp(x) > 0.5` | 2.1012 | 0.8687 | **0.0463** | **45.4×** | **18.8×** |
| `log(x) > -1.0` | 2.0294 | 0.9042 | **0.0467** | **43.5×** | **19.4×** |
