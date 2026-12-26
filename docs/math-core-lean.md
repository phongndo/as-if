# Proving the math core in Lean

[Math core](math-core-cr.md) · [Independent audit](math-audit.md) · [Claim register](claim-register.md)

The [math core](math-core-cr.md) has 100 binary32 functions that were tested on all
2³² inputs. All 100 are also proved in Lean 4 to be correctly rounded. Each has
a Lean definition generated from the C source, which is what its proof is about. The
table [below](#what-is-proved-for-the-other-functions) has the statements.
For the complete case split, [`Spec32`](../real/AsIfReal/Machine/Spec32.lean)
gives a specification and a `*_holds` theorem for each generated definition.
The [scalar ledgers](math-audit.md) record the compiled tests by build.

## From C to Lean

[`lean_core.py`](../tests/oracle/lean_core.py) reads Clang's syntax tree of
[`math_core_cr.h`](../kernels/x86_64/math_core_cr.h), where every type and
conversion is explicit, and writes
[`Source.lean`](../AsIf/MathCore/Source.lean): the 100 functions, `sincosf`, 53
helpers and 382 tables. It stops at any construct that it does not know. The
operations are defined in [`C.lean`](../AsIf/MathCore/C.lean) with the project's
exact nearest-even arithmetic.

The translation is trusted, so three checks guard it:

- `make oracle-lean-source` translates again and fails if the output differs
  from the tracked Lean file. A consistent error in the translator survives.
- `make oracle-lean-core` runs the Lean definitions and the compiled C code. Each
  of 18 operations gets 17,412 operand triples: ties, equal operands and the edges
  of the format. Each function then gets 456 words. This is a sample.
- The operations need their own test. With only the functions compared, `rintf`
  with ties rounded down and `<` replaced by `<=` both passed.
  [`mutations.py`](../tests/mutations.py) keeps these two defects.

The model returns a fixed NaN word, `0x7fc00000`. The
[GPU comparisons](nan-messages.md) show how much information is lost
when all quiet NaNs count as equal. The model also wraps signed overflow
and limits a `while` loop to 64 steps. Each difference needs its own check.

For example, the [cube-root shift](math-core-cr.md#the-cube-root-shift)
translated to a modular shift even when the C left operand was negative.
The theorem below still held. The correction moves the unsigned
conversion before the shift. It leaves the generated definition unchanged.
The [translation tests](../tests/oracle/lean_core_run.py) now check the
operation and function inventories and exercise `clzll` with a zero high
half and nonzero low half. The [x86 experiment](scalar-words.md)
compared an instrumented build with the candidate and with the
mapped image on every input. Those comparisons exercise the actual
builds. They cannot establish the translator's general soundness.

## What is proved for `cbrtf`

[`cbrt_correct`](../AsIf/MathCore/Cbrt.lean) states that for every 32-bit word `x`

```lean
(as_if_cbrtf_cr x).toNat = Cbrt.cbrt F 0x7fc00000 x.toNat
```

- **Right side.** [`Cbrt.cbrt`](../AsIf/Float/Cbrt.lean) is ∛x rounded to
  nearest even. It is defined by comparing x with the cubes of midpoints, in
  integers. `mag_optimal` proves that no other binary32 value is as close to ∛x,
  and `no_tie` that ties do not occur. Zeros and infinities keep their sign.
- **Left side.** The generated definition of the C function. `cbrt_eq` proves that
  it equals the [kernel](../AsIf/Float/CbrtKernel.lean) that the analysis below is
  about, for every word. There is no error-bound axiom.
- **Hypotheses.** None. The theorem covers subnormals, zeros, infinities and
  NaNs.

## What is proved for the other functions

| Function | For every | Theorem |
| --- | --- | --- |
| [`exp2f`](../real/AsIfReal/Exp2.lean) | finite `x` | `Nearest ((2:ℝ)^(real x)) (as_if_exp2f_cr x)` |
| [`expf`](../real/AsIfReal/Exp.lean) | finite `x` | `Nearest (exp (real x)) (as_if_expf_cr x)` |
| [`exp10f`](../real/AsIfReal/Exp10.lean) | finite `x` | `Nearest ((10:ℝ)^(real x)) (as_if_exp10f_cr x)` |
| [`expm1f`](../real/AsIfReal/Expm1.lean) | finite `x` | `Rounds (exp (real x) - 1) (as_if_expm1f_cr x)`, or `x` for a zero |
| [`eluf`](../real/AsIfReal/Elu.lean) | finite `x` | `Rounds (if 0 < real x then real x else exp (real x) - 1) (as_if_eluf_cr x)`, or `x` for a zero |
| [`sinhf`](../real/AsIfReal/Sinh.lean) | finite `x` | `Rounds (sinh (real x)) (as_if_sinhf_cr x)`, or `x` for a zero |
| [`coshf`](../real/AsIfReal/Cosh.lean) | finite `x` | `Nearest (cosh (real x)) (as_if_coshf_cr x)` |
| [`sechf`](../real/AsIfReal/Sech.lean) | finite `x` | `Nearest (1/cosh (real x)) (as_if_sechf_cr x)` |
| [`rsqrtf`](../real/AsIfReal/Rsqrt.lean) | finite `x > 0` | `Nearest (1 / √(real x)) (as_if_rsqrtf_cr x)` |
| [`rcbrtf`](../real/AsIfReal/Rcbrt.lean) | finite `x ≠ 0` | `Rounds (rcbrt (real x)) (as_if_rcbrtf_cr x)`, where `v * rcbrt v ^ 3 = 1` |
| [`rsqrt1pf`](../real/AsIfReal/Rsqrt1p.lean) | finite `x > -1` | `Nearest (1/√(1+real x)) (as_if_rsqrt1pf_cr x)` |
| [`sqrt1pm1f`](../real/AsIfReal/Sqrt1pm1.lean) | finite `x ≥ -1` | `Rounds (√(1+real x) - 1) (as_if_sqrt1pm1f_cr x)`, or `x` for a zero |
| [`hypot1f`](../real/AsIfReal/Hypot1.lean) | finite `x` | `Nearest (√(1 + (real x)^2)) (as_if_hypot1f_cr x)` |
| [`lorentz_gammaf`](../real/AsIfReal/Lorentz.lean) | `\|x\| < 1` | `Nearest (1/√(1-(real x)^2)) (as_if_lorentz_gammaf_cr x)` |
| [`softsignf`](../real/AsIfReal/Softsign.lean) | finite `x` | `Rounds (real x/(1+\|real x\|)) (as_if_softsignf_cr x)`, or `x` for a zero |
| [`cauchy_pdff`](../real/AsIfReal/Cauchy.lean) | finite `x` | `Nearest (1/(π*(1 + real x^2))) (as_if_cauchy_pdff_cr x)` |
| [`log2f`](../real/AsIfReal/Log2.lean) | finite `x > 0`, `x ≠ 1` | `Rounds (logb 2 (real x)) (as_if_log2f_cr x)` |
| [`logf`](../real/AsIfReal/Logf.lean) | finite `x > 0`, `x ≠ 1` | `Rounds (log (real x)) (as_if_logf_cr x)` |
| [`log10f`](../real/AsIfReal/Log10.lean) | finite `x > 0`, `x ≠ 1` | `Rounds (logb 10 (real x)) (as_if_log10f_cr x)` |
| [`sinpif`](../real/AsIfReal/Sinpi.lean) | finite `x` | `Rounds (sin (π*real x)) …`, or the zero below |
| [`cospif`](../real/AsIfReal/Cospi.lean) | finite `x` | `Rounds (cos (π*real x)) …`, or the zero below |
| [`tanpif`](../real/AsIfReal/Tanpi.lean) | finite `x` | `Rounds (tan (π*real x)) …`, or the zero or pole below |
| [`asinf`](../real/AsIfReal/Asin.lean) | `\|x\| ≤ 1` | `Rounds (arcsin (real x)) (as_if_asinf_cr x)`, or `x` for a zero |
| [`atanf`](../real/AsIfReal/Atan.lean) | finite `x` | `Rounds (arctan (real x)) (as_if_atanf_cr x)`, or `x` for a zero |
| [`atanpif`](../real/AsIfReal/Atanpi.lean) | finite `x` | `Rounds (arctan (real x)/π) (as_if_atanpif_cr x)`, or `x` for a zero |
| [`acosf`](../real/AsIfReal/Acos.lean) | `\|x\| ≤ 1` | `Nearest (arccos (real x)) (as_if_acosf_cr x)`, or +0 at 1 |
| [`acospif`](../real/AsIfReal/Acospi.lean) | `\|x\| ≤ 1` | `Nearest (arccos (real x)/π) (as_if_acospif_cr x)`, or +0 at 1 |
| [`asinpif`](../real/AsIfReal/Asinpi.lean) | `\|x\| ≤ 1` | `Rounds (arcsin (real x)/π) (as_if_asinpif_cr x)`, or `x` for a zero |
| [`log_norm_pdf_f`](../real/AsIfReal/LogNormPdf.lean) | finite `x` | `Rounds (log (exp (-(real x^2/2))/√(2*π))) (as_if_log_norm_pdf_f_cr x)` |
| [`atan_over_xf`](../real/AsIfReal/AtOver.lean) | finite `x` | `Nearest (if real x = 0 then 1 else arctan (real x)/real x) (as_if_atan_over_xf_cr x)` |
| [`laplace_cdff`](../real/AsIfReal/Laplace.lean) | finite `x` | `Nearest (if real x < 0 then exp (real x)/2 else 1 - exp (-real x)/2) (as_if_laplace_cdff_cr x)`. `cdf_integral` proves that this is the integral of `exp (-\|t\|)/2` |
| [`coshm1f`](../real/AsIfReal/Coshm1.lean) | finite `x` | `Nearest (cosh (real x) - 1) (as_if_coshm1f_cr x)` |
| [`sinh_over_xf`](../real/AsIfReal/SinhOver.lean) | finite `x` | `Nearest (sinhc (real x)) (as_if_sinh_over_xf_cr x)`, where `sinhc x` is `sinh x/x`, and 1 at 0 |
| [`erff`](../real/AsIfReal/Erff.lean) | finite `x` | `Rounds (erf (real x)) (as_if_erff_cr x)`, or `x` for a zero, where `erf x` is `2/√π * ∫ t in 0..x, exp (-t^2)` |
| [`sigmoid_derivf`](../real/AsIfReal/SigmoidDeriv.lean) | finite `x` | `Nearest (deriv sigmoid (real x)) (as_if_sigmoid_derivf_cr x)` |
| [`tanh_derivf`](../real/AsIfReal/TanhDeriv.lean) | finite `x` | `Nearest (deriv tanh (real x)) (as_if_tanh_derivf_cr x)` |
| [`sigmoidf`](../real/AsIfReal/Sigmoid1.lean) | finite `x` | `Nearest (1/(1 + exp (-real x))) (as_if_sigmoidf_cr x)` |
| [`cauchy_cdff`](../real/AsIfReal/CauchyCdf.lean) | finite `x` | `Nearest (1/2 + arctan (real x)/π) (as_if_cauchy_cdff_cr x)` |
| [`siluf`](../real/AsIfReal/Silu.lean) | finite `x` | `Rounds (real x/(1 + exp (-real x))) (as_if_siluf_cr x)`, or `x` for a zero |
| [`tanhf`](../real/AsIfReal/Tanhf.lean) | finite `x` | `Rounds (tanh (real x)) (as_if_tanhf_cr x)`, or `x` for a zero |
| [`asinhf`](../real/AsIfReal/Asinh.lean) | finite `x` | `Rounds (arsinh (real x)) (as_if_asinhf_cr x)`, or `x` for a zero |
| [`tanh_over_xf`](../real/AsIfReal/TanhOver.lean) | finite `x` | `Nearest (tanhc (real x)) (as_if_tanh_over_xf_cr x)`, where `tanhc x` is `tanh x/x`, and 1 at 0 |
| [`atanhf`](../real/AsIfReal/Atanh.lean) | `\|x\| < 1` | `Rounds (artanh (real x)) (as_if_atanhf_cr x)`, or `x` for a zero |
| [`acoshf`](../real/AsIfReal/Acosh.lean) | finite `x ≥ 1` | `Nearest (arcosh (real x)) (as_if_acoshf_cr x)`, or +0 at 1 |
| [`log_cauchy_pdff`](../real/AsIfReal/LogCauchy.lean) | finite `x` | `Rounds (log (1/(π*(1 + real x^2)))) (as_if_log_cauchy_pdff_cr x)` |
| [`gumbel_cdff`](../real/AsIfReal/Gumbel.lean) | finite `x` | `Nearest (exp (-exp (-real x))) (as_if_gumbel_cdff_cr x)` |
| [`i0f`](../real/AsIfReal/I0.lean) | finite `x` | `Nearest (besselI 0 (real x)) (as_if_i0f_cr x)`, where `besselI n x` is `∑' k, (x/2)^(2*k+n)/(k! * (k+n)!)` |
| [`i1f`](../real/AsIfReal/I1.lean) | finite `x` | `Rounds (besselI 1 (real x)) (as_if_i1f_cr x)`, or `x` for a zero |
| [`lambert_w0f`](../real/AsIfReal/LambertW.lean) | finite `x ≥ -1/e` | `Rounds (lambertW (real x)) (as_if_lambert_w0f_cr x)`, or `x` for a zero, where `lambertW x` is the `w ≥ -1` with `w*exp w = x` |
| [`exp2m1f`](../real/AsIfReal/Exp2m1.lean) | finite `x` | `Rounds ((2:ℝ)^(real x) - 1) (as_if_exp2m1f_cr x)`, or `x` for a zero |
| [`erfcf`](../real/AsIfReal/Erfcf.lean) | finite `x` | `Nearest (erfc (real x)) (as_if_erfcf_cr x)`, where `erfc x` is `1 - erf x` |
| [`softplusf`](../real/AsIfReal/Softplus.lean) | finite `x` | `Nearest (log (1 + exp (real x))) (as_if_softplusf_cr x)` |
| [`mishf`](../real/AsIfReal/Mish.lean) | finite `x` | `Rounds (real x*tanh (log (1 + exp (real x)))) (as_if_mishf_cr x)`, or `x` for a zero |
| [`gelu_tanhf`](../real/AsIfReal/GeluTanh.lean) | finite `x` | `Rounds (real x/2*(1 + tanh (√(2/π)*(real x + 0.044715*real x^3)))) (as_if_gelu_tanhf_cr x)`, or `x` for a zero |
| [`exprelf`](../real/AsIfReal/Exprel.lean) | finite `x` | `Nearest (if real x = 0 then 1 else (exp (real x) - 1)/real x) (as_if_exprelf_cr x)` |
| [`invcloglogf`](../real/AsIfReal/Invcloglog.lean) | finite `x` | `Nearest (1 - exp (-exp (real x))) (as_if_invcloglogf_cr x)` |
| [`logsigmoidf`](../real/AsIfReal/Logsigmoid.lean) | finite `x` | `Rounds (log (1/(1 + exp (-real x)))) (as_if_logsigmoidf_cr x)` |
| [`i0ef`](../real/AsIfReal/I0e.lean) | finite `x` | `Nearest (exp (-\|real x\|)*besselI 0 (real x)) (as_if_i0ef_cr x)` |
| [`i1ef`](../real/AsIfReal/I1e.lean) | finite `x` | `Rounds (exp (-\|real x\|)*besselI 1 (real x)) (as_if_i1ef_cr x)`, or `x` for a zero |
| [`normcdff`](../real/AsIfReal/Normcdf.lean) | finite `x` | `Nearest (normcdf (real x)) (as_if_normcdff_cr x)`, where `normcdf x` is the integral of the normal density up to `x` |
| [`logcoshf`](../real/AsIfReal/Logcosh.lean) | finite `x` | `Nearest (log (cosh (real x))) (as_if_logcoshf_cr x)` |
| [`invsoftplusf`](../real/AsIfReal/Invsoftplus.lean) | finite `x > 0` | `Rounds (log (exp (real x) - 1)) (as_if_invsoftplusf_cr x)` |
| [`exp10m1f`](../real/AsIfReal/Exp10m1.lean) | finite `x` | `Rounds ((10:ℝ)^(real x) - 1) (as_if_exp10m1f_cr x)`, or `x` for a zero |
| [`geluf`](../real/AsIfReal/Gelu1.lean) | finite `x` | `Rounds (gelu (real x)) (as_if_geluf_cr x)`, or `x` for a zero, where `gelu x` is `x*normcdf x` |
| [`logitf`](../real/AsIfReal/Logit.lean) | `0 < x < 1` | `Rounds (log (real x/(1 - real x))) (as_if_logitf_cr x)`, or +0 at 1/2 |
| [`log1mexpf`](../real/AsIfReal/Log1mexp.lean) | finite `x > 0` | `Rounds (log (1 - exp (-real x))) (as_if_log1mexpf_cr x)` |
| [`cloglogf`](../real/AsIfReal/Cloglog.lean) | `0 < x < 1` | `Rounds (log (-log (1 - real x))) (as_if_cloglogf_cr x)` |
| [`k0f`](../real/AsIfReal/K0.lean) | finite `x > 0` | `Nearest (besselK 0 (real x)) (as_if_k0f_cr x)` |
| [`k0ef`](../real/AsIfReal/K0e.lean) | finite `x > 0` | `Nearest (exp (real x)*besselK 0 (real x)) (as_if_k0ef_cr x)`, where `besselK n x` is `∫ t in Ioi 0, exp (-x*cosh t)*cosh (n*t)` |
| [`k1f`](../real/AsIfReal/K1.lean) | finite `x > 0` | `Nearest (besselK 1 (real x)) (as_if_k1f_cr x)` |
| [`k1ef`](../real/AsIfReal/K1e.lean) | finite `x > 0` | `Nearest (exp (real x)*besselK 1 (real x)) (as_if_k1ef_cr x)` |
| [`exp_neg_sqf`](../real/AsIfReal/ExpNegSq.lean) | finite `x` | `Nearest (exp (-(real x)^2)) (as_if_exp_neg_sqf_cr x)` |
| [`erfcxf`](../real/AsIfReal/Erfcx.lean) | finite `x` | `Nearest (erfcx (real x)) (as_if_erfcxf_cr x)`, where `erfcx x` is `exp (x^2)*erfc x` |
| [`e1f`](../real/AsIfReal/E1.lean) | finite `x > 0` | `Rounds (E1 (real x)) (as_if_e1f_cr x)`, where `E1 x` is `∫ t in Ioi x, exp (-t)/t` |
| [`e1ef`](../real/AsIfReal/E1e.lean) | finite `x > 0` | `Rounds (exp (real x)*E1 (real x)) (as_if_e1ef_cr x)` |
| [`erfcinvf`](../real/AsIfReal/ErfcInv.lean) | `0 < x < 2` | `Rounds (erfcInv (real x)) (as_if_erfcinvf_cr x)`, or +0 at 1, where `erfc (erfcInv x) = x` |
| [`erfinvf`](../real/AsIfReal/ErfInv.lean) | `\|x\| < 1` | `Rounds (erfInv (real x)) (as_if_erfinvf_cr x)`, or `x` for a zero, where `erf (erfInv x) = x` |
| [`normcdfinvf`](../real/AsIfReal/NormcdfInv.lean) | `0 < x < 1` | `Rounds (normcdfInv (real x)) (as_if_normcdfinvf_cr x)`, or +0 at 1/2, where `normcdf (normcdfInv x) = x` |
| [`seluf`](../real/AsIfReal/Selu.lean) | finite `x` | `Rounds (if 0 < real x then λ*real x else λ*α*(exp (real x) - 1)) (as_if_seluf_cr x)`, or `x` for a zero, with [λ and α](../real/AsIfReal/SeluConst.lean) in the closed form of the SELU paper |
| [`log1pf`](../real/AsIfReal/Log1p.lean) | finite `x > -1` | `Rounds (log (1 + real x)) (as_if_log1pf_cr x)`, or `x` for a zero |
| [`log2p1f`](../real/AsIfReal/Log2p1.lean) | finite `x > -1` | `Rounds (log (1 + real x)/log 2) (as_if_log2p1f_cr x)`, or `x` for a zero |
| [`norm_pdf_f`](../real/AsIfReal/NormPdf.lean) | finite `x` | `Nearest (exp (-(real x)^2/2)/√(2*π)) (as_if_norm_pdf_f_cr x)` |
| [`dawsnf`](../real/AsIfReal/Dawsn.lean) | finite `x` | `Rounds (dawson (real x)) (as_if_dawsnf_cr x)`, or `x` for a zero, where `dawson x` is `exp (-x^2) * ∫ t in 0..x, exp (t^2)` |
| [`logerfcf`](../real/AsIfReal/Logerfc.lean) | finite `x` | `Rounds (log (erfc (real x))) (as_if_logerfcf_cr x)`, or +0 for a zero |
| [`logndtrf`](../real/AsIfReal/Logndtr.lean) | finite `x` | `Rounds (log (normcdf (real x))) (as_if_logndtrf_cr x)` |
| [`y1f`](../real/AsIfReal/Y1.lean) | finite `x > 0` | `Rounds (besselY 1 (real x)) (as_if_y1f_cr x)` |
| [`log1p_div_xf`](../real/AsIfReal/Log1pDiv.lean) | finite `x > -1` | `Nearest (if real x = 0 then 1 else log (1 + real x)/real x) (as_if_log1p_div_xf_cr x)` |
| [`log10p1f`](../real/AsIfReal/Log10p1.lean) | finite `x > -1` | `Rounds (log (1 + real x)/log 10) (as_if_log10p1f_cr x)`, or `x` for a zero |
| [`y0f`](../real/AsIfReal/Y0.lean) | finite `x > 0` | `Rounds (besselY 0 (real x)) (as_if_y0f_cr x)`, where [`besselY`](../real/AsIfReal/BesselY.lean) is the series with the logarithm (DLMF 10.8.1) |
| [`j1f`](../real/AsIfReal/J1.lean) | finite `x` | `Rounds (besselJ 1 (real x)) (as_if_j1f_cr x)`, or `x` for a zero |
| [`tanf`](../real/AsIfReal/Tanf.lean) | finite `x` | `Rounds (tan (real x)) (as_if_tanf_cr x)`, or `x` for a zero |
| [`digammaf`](../real/AsIfReal/Digamma.lean) | finite `x`, not 0 or a negative integer | `Rounds (digamma (real x)) (as_if_digammaf_cr x)`, where `digamma` is `logDeriv Gamma` |
| [`trigammaf`](../real/AsIfReal/Trigamma.lean) | finite `x`, not 0 or a negative integer | `Nearest (trigamma (real x)) (as_if_trigammaf_cr x)`, where `trigamma` is `deriv digamma` |
| [`j0f`](../real/AsIfReal/J0.lean) | finite `x` | `Rounds (besselJ 0 (real x)) (as_if_j0f_cr x)`, where `besselJ n x` is `∑' k, (-1)^k*(x/2)^(2*k+n)/(k! * (k+n)!)` |
| [`tgammaf`](../real/AsIfReal/Tgamma.lean) | finite `x`, not 0 or a negative integer | `Rounds (Gamma (real x)) (as_if_tgammaf_cr x)` |
| [`sinf`](../real/AsIfReal/Sinf.lean) | finite `x` | `Rounds (sin (real x)) (as_if_sinf_cr x)`, or `x` for a zero |
| [`cosf`](../real/AsIfReal/Sinf.lean) | finite `x` | `Rounds (cos (real x)) (as_if_cosf_cr x)` |
| [`lgammaf`](../real/AsIfReal/Lgamma.lean) | finite `x`, not 0 or a negative integer | `Rounds (log \|Gamma (real x)\|) (as_if_lgammaf_cr x)`, or +0 at 1 and 2 |
| [`sincf`](../real/AsIfReal/TrigSinc.lean) | finite `x` | `Rounds (if real x = 0 then 1 else sin (π*real x)/(π*real x)) (as_if_sincf_cr x)`, or +0 at the other integers |

- **`Nearest v y`** is [defined](../real/AsIfReal/Nearest.lean) for a positive real
  number `v`: `y` is the word that the midpoints between neighboring words select,
  ties to even, with subnormal results and overflow to infinity. `Nearest.unique`
  proves that there is only one such word. For a finite result,
  `Nearest.closest` compares it with every nonnegative finite word.
- **`Rounds v y`** is `Nearest` on the magnitude of a nonzero `v` and requires
  its sign even on underflow to zero. Exact zeros have separate rules.
- **Zeros and poles** are part of the trigonometric statements. At an integer, `sinpif`
  gives a zero with the sign of `x`, and `tanpif` the same with the sign flipped if the
  integer is odd. `cospif` gives +0 where the cosine is 0. At `k + ½`, `tanpif` gives +∞
  for even `k` and −∞ for odd `k`.
- **The real functions** use Mathlib and the definitions linked in the table.
  `real x` is the exact value of a finite word.
- **Other inputs.** The specifications include infinities and NaNs.
  Theorems such as `expf_special` and `logf_one` handle exceptional inputs
  and exact values. For example, `logf` gives +0 at 1, −∞ at either zero
  and NaN for negative arguments. The shifted logarithms have different domains.

More than 40 functions of the math core share one exponential, `asif_exp_df_scaled`.
[`exp_core`](../real/AsIfReal/ExpCore.lean) bounds its relative error against Mathlib's
exponential for a double-word argument of size up to 2^7.
[`sincos_reduced`](../AsIf/MathCore/SincosCore.lean) does the same for the shared sine and
cosine, [`div_near`](../AsIf/MathCore/TanpiDiv.lean) for the double-word division, and
[`pi_near`](../real/AsIfReal/Pi.lean) bounds π to 2^-100.

Mathlib is needed for the real functions only. [`real/`](../real/lakefile.toml) is a
separate package, so the main library still has no dependency.

## What these proofs do not cover

- **Arbitrary compiled code.** Applying the source result to a build requires
  trusting the translation, compiler and flags. The [machine proofs](machine-code.md)
  separately connect [specific linked images](../real/AsIfReal/Machine/Functions32.lean)
  to the same specifications under their own machine and caller assumptions.
- **Other environments.** Rounding is to nearest even with gradual underflow.
  These result statements do not prescribe exception flags or `errno`.
- **The AVX-512, NEON, Metal and CUDA versions.** Their
  [sweeps](math-audit.md#what-the-vector-and-device-sweeps-observe) compare
  fixed lane assignments or digests of outputs.

## Method

The computed value before the last rounding must lie on the right side of every
midpoint. The proofs split that into an error bound and a separation.

1. **Error analysis.** [`Program`](../AsIf/Float/Program.lean) takes a list of
   binary32 operations. It tracks each value as a polynomial in the input and one
   symbol per rounding, with rational coefficients and a remainder. Cancellation
   between correlated errors is kept, which interval arithmetic would lose.
   `check_sound` proves that a successful check bounds the distance from the
   computed value to a polynomial.
2. **Separation.** A sweep proves that the exact value is farther from every
   midpoint than that bound, except on a short list of inputs. It evaluates a
   polynomial in many packed lanes of one large integer, so one kernel step handles
   thousands of inputs. For `cbrtf`, [`CbrtGap`](../AsIf/Float/CbrtGap.lean) uses the
   cubic that decides the side. For the others, [`Sweep`](../AsIf/Float/Sweep.lean) uses
   Taylor polynomials with rational coefficients of any degree. For `logf` and `log10f`,
   [`LogfCross`](../AsIf/MathCore/LogfCross.lean) walks over the midpoints of the results
   instead of the inputs, which are far more numerous.
3. **Exceptions.** The kernel runs the whole program on the listed inputs: 414 for
   `cbrtf`, [598 reduced arguments](../AsIf/MathCore/Exp2Grid.lean) for `exp2f` and 69
   for `rsqrtf`. `expf`, `exp10f` and `tanpif` have thousands, which take most of their time.
   How a list was found does not matter: an input missing from it makes step 2
   fail.
4. **Exponents.** The exponent scales the result. [`Cut`](../AsIf/MathCore/Cut.lean)
   carries the comparison from one binade to all of them, subnormal results
   included.
5. **The real function.** For the exponentials, Mathlib bounds the distance from the
   polynomial to the function, for `exp2f` by 2^-80, which is far below the separation.

The 598 reduced arguments in the proof of `exp2f` are cases left open by a
bound. The C code looks up only 14 inputs. For one of those,
[`hard_input_is_wrong`](../AsIf/MathCore/Exp2Reject.lean) shows the wrong side, and
`selected_entry` proves all 14 table results. For `expf`, `hard_inputs_are_wrong` shows
the same for every table entry. For `exp10f` one of the 27 entries,
[`0xc2349e35`](../AsIf/MathCore/Exp10Reject.lean), is not needed: the arithmetic is
right there.

Two earlier [lemmas](../AsIf/Optimizations/MathCoreCR.lean) cannot establish
correct rounding by themselves. `payne_hanek_bit_alignment` proves arithmetic
on bit positions without inspecting the table or its product. `applyHardTable_exact`
assumes every stored result is right and the computation is right on every
other input. A wrong stored word violates a hypothesis of that lemma. The
function proofs must discharge the numerical cases themselves.

The kernel evaluates all of this. `native_decide` is not used, so the compiler
of Lean is not trusted. The long computations are in
numbered modules, whose names [`replay_shards.py`](../tools/replay_shards.py) lists. The
kernel keeps every number of a computation until its theorem is checked, so each theorem
there covers a few runs only. Joined into one theorem per module, they needed 22 to 30 GiB and did not
build on the 32 GB host.

## What the proofs found in the C code

The generated definitions keep the following low words from
[`math_core_cr.h`](../kernels/x86_64/math_core_cr.h). The proofs establish the
specified outputs with those constants even where the nearest low word differs.

| Function | Low word of | In the code | Nearest |
| --- | --- | --- | --- |
| `tgammaf`, 2^-53 ≤ \|x\| < 2^-26 | Euler's constant | `0x32127677` | `0xb1e4127a` |
| `digammaf` | 1/120 | `0xaf888889` | `0xafeeeeef` |
| `trigammaf`, tiny \|x\| | π²/6 | `0x322582c3` | `0x3214c1f5` |
| `lambert_w0f`, first guess | e | `0x33a2bb56` | `0x33b14577` |

Some entries of the exception tables are not needed, because the arithmetic is right
there: `0xb76c9f62` for [`erfcf`](../AsIf/MathCore/ErfcfReject.lean), `0x80395b45` for
[`seluf`](../AsIf/MathCore/SeluReject.lean), and two of 32 for
[`tgammaf`](../AsIf/MathCore/TgammaReject.lean).

## Check it

```sh
make proof                 # builds the theorem and audits its axioms
make replay                # checks every declaration again with leanchecker
make proof-real            # the same for real/, after a download of Mathlib's cache
make oracle-lean-source    # regenerates the definitions and checks the tracked copy
make oracle-lean-core      # runs them against the compiled C code
```

Each function has a module named `Reject`, such as
[`Exp2Reject`](../AsIf/MathCore/Exp2Reject.lean). They prove that the checks fail when an
exception is missing, when an error term is dropped, when a constant is wrong, or
when a table result is one unit off. [`mutations.py`](../tests/mutations.py) edits the C function, a
generated table and two operations.
