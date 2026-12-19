# LLM Activation & Gating Preimage Elimination (`as-if-actgate`)

## Mathematical Foundation (`AsIf/Optimizations/ActivationGate.lean`)

`AsIf/Optimizations/ActivationGate.lean` proves (for any IEEE-754 binary format `f`:
`binary16`, `bfloat16`, `binary32`, `binary64`, with zero `sorry`, strictly
`[propext, Classical.choice, Quot.sound]`, replayed via `leanchecker --fresh --verbose`):

- `word_fneg_antitone`: exact IEEE-754 sign-bit flip `fneg` reverses the total ordered rank on `[-∞, +∞]` and preserves `NaN`.
- `fadd_one_pos_and_mono`: `u ↦ fadd(1, u)` maps `[+0, +∞]` into `[1, +∞]` and is monotone non-decreasing under IEEE-754 round-to-nearest-even.
- `fdiv_one_pos_and_antitone`: `d ↦ fdiv(1, d)` maps `(0, +∞]` into `[+0, +∞]` and is antitone under IEEE-754 round-to-nearest-even.
- `sigmoid_monoSpec` & `sigmoid_ordGt_single_fcmp`: the **exact 3-rounding IEEE-754 composition**
  `sigmoid(x) = fdiv(1, fadd(1, expFn(fneg(x))))` satisfies `AsIf.MonotoneCompare.MonoSpec f _ 1`.

Consequently, EVERY ordered or unordered IEEE-754 comparison against a constant threshold `p`
for `sigmoid(x)`, `tanh(x)`, and `erf(x)` collapses to **ONE SINGLE `fcmp`** (or a constant
boolean when `p` is outside the function's range) across all `2^32` / `2^64` IEEE-754 bit
patterns, preserving `±0`, subnormals, `±∞`, and `qNaN`/`sNaN` bit-for-bit.

### Critical 3-Rounding IEEE-754 Discovery

An exhaustive all-`2^32` binary32 sweep on Zen 5 (glibc 2.44) revealed that the standard
3-rounding implementation `1.0f / (1.0f + expf(-x))` disagrees with the single-rounded
real-valued `(float)(1.0 / (1.0 + exp(-(double)x)))` on **170,681,862 binary32 inputs**
(including an asymmetric 5-ULP plateau around `sigmoid(x) == 0.8f` and an asymmetric
plateau around `0.5f` on `[-2^-23, +1.5 * 2^-24]`). A naive compiler pass computing real-valued
`logit(p)` would misclassify millions of thresholds.

Therefore `llvm/ActGate.h` computes `sigmoid` cuts by simulating the **exact 3-rounding
IEEE-754 chain**: certified 106-bit `RN(exp(-x))` → `llvm::APFloat::add` (RN-even) →
`llvm::APFloat::divide` (RN-even).

For `tanh(x)` and `erf(x)`, `llvm/ActGate.h` uses cancellation-free 106-bit double-double
evaluators (factored `x * g(2x) / (1 + x * g(2x))` for small `|x|` in `tanh`; positive
Kummer series for `|x| <= 3.5` and Laplace continued fraction for `erfc` when `|x| > 3.5`),
plus **tail-direct comparison** (`2/(e^{2|x|}+1)` and `erfc(|x|)` against `1 - |midpoint|`),
certifying even extreme binary64 saturation cuts (`tanh(x) < 1.0` ↔ `x <= 0x40330FC1931F09C9`,
`erf(x) < 1.0` ↔ `x <= 0x4017AFB48DC96626`) where 80-bit `long double` suffers double-rounding!

## Verification

- **Lean**: `AsIf/Optimizations/ActivationGate.lean` audited in `tests/Audit.lean`
  (10,705 total audited theorems) and replayed with
  `leanchecker --fresh --verbose AsIf.Optimizations.ActivationGate`.
- **LLVM 23 FileCheck (`make actgate-ir`)**: 11 positive tests (scalar f32/f64, fixed-width
  vectors `<16 x float>` / `<8 x float>`, commuted `fadd`, `fsub -0.0, x`, saturation cuts,
  out-of-range constant folding, unordered predicates) and 7 strict refusal controls
  (`fast`, `nobuiltin`, multi-use, `strictfp`, non-IEEE denormals, scalable vectors, dynamic
  threshold).
- **Multi-Target Codegen (`make multiarch-codegen`)**: verified clean single-compare lowering
  with zero transcendental calls across `nvptx64` (`sm_90`), `amdgcn` (`gfx1100`),
  `aarch64`, and `riscv64`.
- **Native Differential (`make actgate-native`)**: 26 unmodified C functions (19 binary32 +
  7 binary64, including antitone 2-class softmax / 2-expert MoE router `1 / (1 + exp(z))`)
  passed **42,294,527 comparisons with 0 mismatches**, and independently reproduced on live
  Zen 5 glibc 2.44 our Lean-proved `SoftmaxArgmax` counterexample.

## Softmax Argmax Counterexample & 2-Class Softmax / MoE Router Gates

In [`AsIf/Optimizations/SoftmaxArgmax.lean`](../AsIf/Optimizations/SoftmaxArgmax.lean)
(audited strictly under `{propext, Classical.choice, Quot.sound}`, replayed via
`leanchecker --fresh --verbose AsIf.Optimizations.SoftmaxArgmax`), we establish three
theorems directly addressing softmax elimination in LLMs and classifiers:

1. **Formal Counterexample to Folklore `argmax(softmax(z)) = argmax(z)` (`exp_near_zero_rounds_to_one_counterexample`)**:
   On IEEE-754 `binary32`, `z₀ = 0x3e7fffff` (`0.25 - 2^-26`) and `z₁ = 0x3e800000` (`0.25`)
   satisfy `z₀ < z₁` (so `argmax(z) = 1`), yet `fsub(z₀, z₁) = -2^-26` (`0xb2800000`) and
   `exp(-2^-26) ∈ [1 - 2^-26, 1]` rounds to `1.0f = exp(0)` under round-to-nearest-even —
   creating an exact `0.5f == 0.5f` softmax tie where lowest-index-wins `argmax(softmax(z)) = 0 ≠ 1`
   (confirmed live on Zen 5 glibc 2.44 in `make actgate-native`).
2. **Exact Separation Sufficiency (`fdiv_strict_of_gap`)**:
   Whenever `0 ≤ a < b` satisfy `2^22 * (b - a) > b` (`b - a > 2^-22 * b ≈ 2.38e-7 * b`, just
   2 ULPs at `b = 1.0f`) and `b / S` lands in the normal `binary32` range, IEEE-754 division
   preserves strict order `RN(a / S) < RN(b / S)` for **every** positive denominator `S > 0`.
   Thus eliminating `softmax` in `argmax(softmax(z))` is 100% formally sound whenever every
   runner-up logit satisfies `exp(z_j - m) < 1 - 2^-22`.
3. **Antitone 2-Class Softmax & 2-Expert MoE Router Lowering (`invSigmoid_antitone`)**:
   `1 / (1 + exp(z))` (e.g., `1 / (1 + exp(b - a)) > 0.8f`) is total antitone on `[-∞, +∞]`
   and maps `NaN → NaN`. `as-if-actgate` matches it directly without emitting `fneg`,
   lowering `1 / (1 + exp(b - a)) > τ` to ONE `fsub` + ONE `fcmp olt (b - a), -cut(τ)` in
   both scalar and fixed-width vector IR (`<8 x float>`).
- **Exhaustive ALL-`2^32` Binary32 Sweep on Zen 5** (`benchmarks/actgate_bench.c`, 3.60 s, 16 threads):
  - `sigmoid(x) > 0.8f`: **0 / 4,294,967,296** CR errors, **0** glibc 2.44 diffs, **0** `libmvec` diffs.
  - `tanhf(x) > 0.5f`: **0 / 4,294,967,296** CR errors, **0** glibc 2.44 diffs (**1** boundary
    misclassification caught in glibc 2.44 AVX-512 `_ZGVeN16v_tanhf`).
  - `erff(x) > 0.5f`: **0 / 4,294,967,296** CR errors, **0** glibc 2.44 diffs (**1** boundary
    misclassification caught in glibc 2.44 AVX-512 `_ZGVeN16v_erff`).

## Zen 5 Paired-Block Performance (CPU 11, 40 Rotating Blocks, Unmodified C)

Compiled from identical C (`benchmarks/actgate_llvm.c`) under strict
`-O3 -march=native -fno-fast-math -ffp-contract=off -fno-math-errno` (bit-for-bit verified
against stock glibc 2.44):

| Workload | `N` | Stock Clang 23 | AVX-512 `libmvec` | `as-if-actgate` | vs Stock | vs `libmvec` |
|---|---:|---:|---:|---:|---:|---:|
| `sigmoidf > 0.8f` | 4,096 | `1.355 ns` | `0.1587 ns` | `0.0167 ns` | **81.2×** | **9.5×** |
| `tanhf > 0.5f` | 4,096 | `2.441 ns` | `0.1663 ns` | `0.0155 ns` | **157.7×** | **10.7×** |
| `erff > 0.5f` | 4,096 | `3.142 ns` | `0.2899 ns` | `0.0177 ns` | **177.1×** | **16.3×** |
| `sigmoid > 0.8` | 4,096 | `2.300 ns` | `1.1387 ns` | `0.0255 ns` | **90.3×** | **44.7×** |
| `tanh > 0.5` | 4,096 | `6.750 ns` | `0.7553 ns` | `0.0284 ns` | **237.9×** | **26.6×** |
| `erf > 0.5` | 4,096 | `17.708 ns` | `0.6945 ns` | `0.0259 ns` | **684.7×** | **26.9×** |
| `sigmoidf > 0.8f` | 65,536 | `1.396 ns` | `0.1580 ns` | `0.0209 ns` | **66.9×** | **7.6×** |
| `tanhf > 0.5f` | 65,536 | `2.531 ns` | `0.1726 ns` | `0.0207 ns` | **122.1×** | **8.3×** |
| `erff > 0.5f` | 65,536 | `3.506 ns` | `0.2994 ns` | `0.0207 ns` | **169.4×** | **14.5×** |
| `sigmoid > 0.8` | 65,536 | `2.466 ns` | `1.2195 ns` | `0.0288 ns` | **85.7×** | **42.4×** |
| `tanh > 0.5` | 65,536 | `7.582 ns` | `0.8205 ns` | `0.0336 ns` | **225.4×** | **24.4×** |
| `erf > 0.5` | 65,536 | `18.462 ns` | `0.7150 ns` | `0.0340 ns` | **543.5×** | **21.1×** |

### Scope & Honest Caveats
- `as-if-actgate` preserves exact correctly-rounded IEEE-754 semantics for `tanh`/`erf` and
  exact 3-rounding IEEE-754 semantics (`RN(exp(-x))`, then IEEE `fadd` and `fdiv`) for `sigmoid`.
- Like `as-if-explog`, the pass assumes `libm` calls are pure (`readnone`/`-fno-math-errno`)
  and correctly rounded; on platforms whose `libm` has 1-ULP errors (such as glibc `libmvec`
  on 1 binary32 input each for `tanhf > 0.5f` and `erff > 0.5f`), the pass produces the exact
  correctly-rounded mathematical answer rather than reproducing the vector library's 1-ULP bug.
- Any threshold within `2^-75` of a rounding midpoint is conservatively refused (leaving the
  original call untouched).
