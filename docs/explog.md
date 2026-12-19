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

## Verification & Real-Silicon Results

- **Native differential verification (`make explog-native`)**:
  **30,904,586** native Zen 5 comparisons across `expf`, `exp2f`, `logf`,
  `log2f`, `exp`, `exp2`, `log`, `log2` (including `±5,000` ULP sweeps around
  every cut boundary, underflow to `0.0f`, overflow to `+Inf`, negative inputs
  to `log`, `±0`, subnormals, `±Inf`, `qNaN`, `sNaN`, and a 2.1M-point stride
  across binary32) matched the independent 80-bit `long double` oracle with
  **0 mismatches**.
- **Confirmatory Zen 5 paired-block archive (`benchmarks/evidence/explog.tar.gz`)**:
  Pre-registered in [benchmarks/explog-plan.md](../benchmarks/explog-plan.md),
  replayed by `python3 -B benchmarks/explog_evidence.py --show` (60 comparisons,
  1,800 paired blocks, 2 link layouts × 3 seeds `11, 29, 47`, pinned CPU 11,
  strict `-fno-fast-math -ffp-contract=off -fno-math-errno`, bit-for-bit
  SHA-256 verified across every run):

| Workload (`N`) | Baseline | Baseline (`ns/el`) | `as-if-explog` (`ns/el`) | Speedup Range |
|---|---|---:|---:|---:|
| `expf(x) > 0.5f` (`4,096`) | Stock Clang 23 | `1.2035–1.2066` | **`0.0155–0.0164`** | **`73.4×–77.9×`** |
| `expf(x) > 0.5f` (`4,096`) | AVX-512 `libmvec` | `0.1396–0.1401` | **`0.0138–0.0166`** | **`8.4×–10.2×`** |
| `logf(x) > -1.0f` (`4,096`, incl. `x ≤ 0`) | Stock Clang 23 | `1.3509–1.3608` | **`0.0161–0.0178`** | **`76.2×–84.5×`** |
| `logf(x) > -1.0f` (`4,096`, incl. `x ≤ 0`) | AVX-512 `libmvec` | `0.7075–0.7149` | **`0.0161–0.0161`** | **`43.8×–44.6×`** |
| `expf(x) > 0.5f` (`65,536`, L2) | Stock Clang 23 | `1.2028–1.2068` | **`0.0239–0.0258`** | **`46.7×–50.5×`** |
| `exp(x) > 0.5` (`4,096`, FP64) | Stock Clang 23 | `2.0664–2.0689` | **`0.0258–0.0288`** | **`71.7×–80.1×`** |
| `exp(x) > 0.5` (`4,096`, FP64) | AVX-512 `libmvec` | `0.8109–0.8121` | **`0.0251–0.0293`** | **`27.7×–32.4×`** |
| `log(x) > -1.0` (`4,096`, FP64, incl. `x ≤ 0`) | Stock Clang 23 | `2.1459–2.1991` | **`0.0263–0.0290`** | **`75.4×–83.6×`** |
| `log(x) > -1.0` (`4,096`, FP64, incl. `x ≤ 0`) | AVX-512 `libmvec` | `1.1520–1.2019` | **`0.0267–0.0291`** | **`39.5×–44.7×`** |
| `exp(x) > 0.5` (`65,536`, FP64, L2) | Stock Clang 23 | `2.0656–2.0668` | **`0.0426–0.0433`** | **`47.7×–48.5×`** |

Note: the `log` inputs intentionally span `[-0.25, 2.25]` (including negative
inputs where `log` returns `NaN`), exposing `libmvec`'s slow lane handler
(`0.71 ns/el` FP32, `1.18 ns/el` FP64) whereas `as-if-explog` resolves the
entire domain with a single `vcmpps`/`vcmppd`. On purely positive `exp`/`expf`
inputs (zero `libmvec` slow paths), `as-if-explog` still achieves `8.4×–10.2×`
(FP32) and `27.7×–32.4×` (FP64) over AVX-512 `libmvec`.

- **Physical AMD RDNA 2 GPU benchmark (`make gpu-explog-bench`, `RADV RAPHAEL_MENDOCINO`,
  PCI `1002:13c0`, 16.78M `expf+logf` pairs, device-local HW timestamps)**:
  - `explog_gpu_asif.spv` (single-`fcmp` preimages): **`0.0197 ns/pair`**
    (`p25=0.0197`, `p75=0.0197`), **0 / 65,536** rows mismatched.
  - `explog_gpu_base.spv` (hardware GLSL `Exp`/`Log` SFU): **`0.0443 ns/pair`**
    (`p25=0.0443`, `p75=0.0443`), **1 / 65,536** boundary row mismatched.
  - Result: **`2.24×` faster than AMD hardware transcendental SFU instructions**,
    while eliminating the SFU's boundary rounding error.
