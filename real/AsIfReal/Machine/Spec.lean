import AsIfReal.Math64.Total

/-!
What each function of one binary64 word has to return, once for all machines: the theorems about
x86-64, AArch64, PTX and StableHLO refer to these. They are the statements of
`AsIfReal.Math64.Total`, which proves them for the Lean definitions, for all words.

`Nearest64 v y` and `Rounds64 v y`: the word `y` is the real number `v` rounded to nearest, ties to
even (see `TotalPairs`). `Total.Odd0 g` gives the argument itself for a zero.
-/

namespace AsIfReal.Machine

open AsIf AsIf.Math64 AsIfReal.Math64

/-- `A` is the result for `+inf`, `B` for `-inf`, and `R x y` says that `y` is right for the finite
word `x`. The result for a NaN is a NaN. -/
structure Spec where
  A : W64
  B : W64
  R : W64 → W64 → Prop

/-- The definition `f` with a number of steps ends for all words, with the right result. -/
def Spec.Holds (S : Spec) (f : ℕ → W64 → Option W64) : Prop := Total.OnWords f S.A S.B S.R

namespace Spec
open Total Classical

/-- `exp`: e^x. -/
noncomputable def exp : Spec where
  A := inf
  B := 0#64
  R := fun x y => Nearest64 (Real.exp (real64 x)) y
theorem exp_holds : exp.Holds as_if_exp_cr := exp_total

/-- `exp2`: 2^x. -/
noncomputable def exp2 : Spec where
  A := inf
  B := 0#64
  R := fun x y => Nearest64 ((2:ℝ)^(real64 x)) y
theorem exp2_holds : exp2.Holds as_if_exp2_cr := exp2_total

/-- `exp10`: 10^x. -/
noncomputable def exp10 : Spec where
  A := inf
  B := 0#64
  R := fun x y => Nearest64 ((10:ℝ)^(real64 x)) y
theorem exp10_holds : exp10.Holds as_if_exp10_cr := exp10_total

/-- `expm1`: e^x - 1. -/
noncomputable def expm1 : Spec where
  A := inf
  B := mone
  R := Odd0 fun v => Real.exp v - 1
theorem expm1_holds : expm1.Holds as_if_expm1_cr := expm1_total

/-- `cosh`: cosh x. -/
noncomputable def cosh : Spec where
  A := inf
  B := inf
  R := fun x y => Rounds64 (Real.cosh (real64 x)) y
theorem cosh_holds : cosh.Holds as_if_cosh_cr := cosh_total

/-- `sinh`: sinh x. -/
noncomputable def sinh : Spec where
  A := inf
  B := minf
  R := Odd0 Real.sinh
theorem sinh_holds : sinh.Holds as_if_sinh_cr := sinh_total

/-- `tanh`: tanh x. -/
noncomputable def tanh : Spec where
  A := one
  B := mone
  R := Odd0 Real.tanh
theorem tanh_holds : tanh.Holds as_if_tanh_cr := tanh_total

/-- `sin`: sin x. -/
noncomputable def sin : Spec where
  A := nan
  B := nan
  R := Odd0 Real.sin
theorem sin_holds : sin.Holds as_if_sin_cr := sin_total

/-- `cos`: cos x. -/
noncomputable def cos : Spec where
  A := nan
  B := nan
  R := fun x y => Rounds64 (Real.cos (real64 x)) y
theorem cos_holds : cos.Holds as_if_cos_cr := cos_total

/-- `sinpi`: sin πx. -/
noncomputable def sinpi : Spec where
  A := nan
  B := nan
  R := fun x y =>
    if Real.sin (Real.pi * real64 x) = 0 then y = x &&& 0x8000000000000000#64
    else Rounds64 (Real.sin (Real.pi * real64 x)) y
theorem sinpi_holds : sinpi.Holds as_if_sinpi_cr := sinpi_total

/-- `cospi`: cos πx. -/
noncomputable def cospi : Spec where
  A := nan
  B := nan
  R := fun x y =>
    if Real.cos (Real.pi * real64 x) = 0 then y = 0#64
    else Rounds64 (Real.cos (Real.pi * real64 x)) y
theorem cospi_holds : cospi.Holds as_if_cospi_cr := cospi_total

/-- `tan`: tan x. -/
noncomputable def tan : Spec where
  A := nan
  B := nan
  R := Odd0 Real.tan
theorem tan_holds : tan.Holds as_if_tan_cr := tan_total

/-- `tanpi`: tan πx. -/
noncomputable def tanpi : Spec where
  A := nan
  B := nan
  R := fun x y =>
    if real64 x = ⌊real64 x⌋ then
      y = if x.toNat < 2^63 ↔ ⌊real64 x⌋ % 2 = 0 then 0#64 else 0x8000000000000000#64
    else if real64 x = ⌊real64 x⌋ + 1/2 then y = if ⌊real64 x⌋ % 2 = 0 then inf else minf
    else Rounds64 (Real.tan (Real.pi * real64 x)) y
theorem tanpi_holds : tanpi.Holds as_if_tanpi_cr := tanpi_total

/-- `log`: ln x. -/
noncomputable def log : Spec where
  A := inf
  B := nan
  R := Log Real.log
theorem log_holds : log.Holds as_if_log_cr := log_total

/-- `log2`: log₂ x. -/
noncomputable def log2 : Spec where
  A := inf
  B := nan
  R := Log (Real.logb 2)
theorem log2_holds : log2.Holds as_if_log2_cr := log2_total

/-- `log10`: log₁₀ x. -/
noncomputable def log10 : Spec where
  A := inf
  B := nan
  R := Log (Real.logb 10)
theorem log10_holds : log10.Holds as_if_log10_cr := log10_total

/-- `log1p`: ln (1+x). -/
noncomputable def log1p : Spec where
  A := inf
  B := nan
  R := fun x y =>
    if mag x = 0 then y = x
    else if x = mone then y = minf
    else if real64 x < -1 then y = nan
    else Rounds64 (Real.log (1 + real64 x)) y
theorem log1p_holds : log1p.Holds as_if_log1p_cr := log1p_total

/-- `asinh`: arsinh x. -/
noncomputable def asinh : Spec where
  A := inf
  B := minf
  R := Odd0 Real.arsinh
theorem asinh_holds : asinh.Holds as_if_asinh_cr := asinh_total

/-- `acosh`: arcosh x. -/
noncomputable def acosh : Spec where
  A := inf
  B := nan
  R := fun x y =>
    if x = one then y = 0#64
    else if real64 x < 1 then y = nan
    else Rounds64 (Real.arcosh (real64 x)) y
theorem acosh_holds : acosh.Holds as_if_acosh_cr := acosh_total

/-- `atanh`: artanh x. -/
noncomputable def atanh : Spec where
  A := nan
  B := nan
  R := fun x y =>
    if mag x = 0 then y = x
    else if x = one then y = inf
    else if x = mone then y = minf
    else if 1 < |real64 x| then y = nan
    else Rounds64 (Real.artanh (real64 x)) y
theorem atanh_holds : atanh.Holds as_if_atanh_cr := atanh_total

/-- `atan`: arctan x. -/
noncomputable def atan : Spec where
  A := 0x3ff921fb54442d18#64
  B := 0xbff921fb54442d18#64
  R := Odd0 Real.arctan
theorem atan_holds : atan.Holds as_if_atan_cr := atan_total.1

/-- `atanpi`: (arctan x)/π. -/
noncomputable def atanpi : Spec where
  A := 0x3fe0000000000000#64
  B := 0xbfe0000000000000#64
  R := Odd0 fun v => Real.arctan v / Real.pi
theorem atanpi_holds : atanpi.Holds as_if_atanpi_cr := atanpi_total

/-- `asin`: arcsin x. -/
noncomputable def asin : Spec where
  A := nan
  B := nan
  R := fun x y =>
    if mag x = 0 then y = x
    else if 1 < |real64 x| then y = nan
    else Rounds64 (Real.arcsin (real64 x)) y
theorem asin_holds : asin.Holds as_if_asin_cr := asin_total

/-- `asinpi`: (arcsin x)/π. -/
noncomputable def asinpi : Spec where
  A := nan
  B := nan
  R := fun x y =>
    if mag x = 0 then y = x
    else if 1 < |real64 x| then y = nan
    else Rounds64 (Real.arcsin (real64 x) / Real.pi) y
theorem asinpi_holds : asinpi.Holds as_if_asinpi_cr := asinpi_total

/-- `acos`: arccos x. -/
noncomputable def acos : Spec where
  A := nan
  B := nan
  R := fun x y =>
    if x = one then y = 0#64
    else if 1 < |real64 x| then y = nan
    else Rounds64 (Real.arccos (real64 x)) y
theorem acos_holds : acos.Holds as_if_acos_cr := acos_total

/-- `acospi`: (arccos x)/π. -/
noncomputable def acospi : Spec where
  A := nan
  B := nan
  R := fun x y =>
    if x = one then y = 0#64
    else if 1 < |real64 x| then y = nan
    else Rounds64 (Real.arccos (real64 x) / Real.pi) y
theorem acospi_holds : acospi.Holds as_if_acospi_cr := acospi_total

end Spec

end AsIfReal.Machine
