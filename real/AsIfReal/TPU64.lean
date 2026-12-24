import AsIf.TPU.HLO.Fuel
import AsIf.TPU.HLO.Text64
import AsIfReal.Machine.Spec
import AsIfReal.Machine.Spec2

/-!
From the StableHLO text of the binary64 functions to real numbers.

`AsIf.TPU.HLO.Text64` proves that each public function of `kernels/tpu/hlo/math64.mlir` computes its
Lean definition in each lane, and `Spec` and `Spec2` prove for all words what the definition
gives. Here both are one statement. It is about the text, with the meaning that `AsIf.TPU.HLO.Sem`
gives to its operations. XLA and the machine code of a TPU are not part of it.

* `Gives k g a S`: the function `g` gives one word for the arguments `a`, and `S` holds for it.
* `Flagged k g a S`: it gives a flag and a word, and `S` holds for the word **if the flag is true**.
  A false flag says that the text did not decide the rounding. The word is then not a result, and no
  theorem here says for which arguments that happens.

`k` is the type of the word, `.d` for 64 bits and `.w` for 32. Both hold for each choice `E` of what
StableHLO leaves open. The specifications are those of the compiled functions: `Machine/Spec.lean`
for one word, and `Machine/Spec2.lean` for two and three. For a NaN the result is one fixed word.
-/

namespace AsIfReal.TPU64
open AsIf AsIf.Math64 AsIf.TPU.HLO AsIfReal AsIfReal.Machine AsIfReal.Math64
open Classical

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

def Gives {α : Type} (k : α → Val) (g : ℕ) (a : List Val) (S : α → Prop) : Prop :=
  ∀ E : Free, ∃ v, run E Text64.module g a = some [k v] ∧ S v

def Flagged {α : Type} (k : α → Val) (g : ℕ) (a : List Val) (S : α → Prop) : Prop :=
  ∀ E : Free, ∃ b v, run E Text64.module g a = some [.b b, k v] ∧ (b = true → S v)

/-- `y` is right for the word `x`: what `S.Holds f` says about `x` and the result `y` of `f`. -/
def Right (S : Spec) (x y : W64) : Prop :=
  if 0x7ff0000000000000 < Total.mag x then y = Total.nan else if x = Total.inf then y = S.A
  else if x = Total.minf then y = S.B else Total.mag x < 0x7ff0000000000000 ∧ S.R x y

/-- With a true flag the value for `k` steps is the value for each larger number, so it is the one
that the theorem for enough steps speaks about. -/
theorem flagged {α : Type} {c : α → Val} {f : ℕ → Option α} {S : α → Prop} {g k : ℕ} {a : List Val}
    (h : ∃ r, TotalPairs.Ends f r ∧ S r) (m : ∀ n m, n ≤ m → Grows (f n) (f m))
    (t : ∀ E, ∃ b v, run E Text64.module g a = some [.b b, c v] ∧ f k = opt b v) :
    Flagged c g a S := by
  intro E
  obtain ⟨b, v, e, p⟩ := t E
  refine ⟨b, v, e, fun hb => ?_⟩
  subst hb
  obtain ⟨r, ⟨n, hn⟩, s⟩ := h
  have q : f (max k n) = some v := m k _ (le_max_left _ _) v p
  exact Option.some.inj ((hn _ (le_max_right _ _)).symm.trans q) ▸ s

theorem gives {α : Type} {c : α → Val} {g : ℕ} {a : List Val} {S : α → Prop} {v : α} (h : S v)
    (t : ∀ E, run E Text64.module g a = some [c v]) : Gives c g a S := fun E => ⟨v, t E, h⟩

namespace One
open Total

/-! ## One word of 64 bits -/

theorem cbrt (x : W64) : Gives .d (txt% "@as_if_cbrt_cr") [.d x] (Right ⟨inf, minf, fun x y =>
    if mag x = 0 then y = x else ∃ c : ℝ, c^3 = real64 x ∧ Rounds64 c y⟩ x) := by
  obtain ⟨y, ⟨n, e⟩, h⟩ := cbrt_total x
  exact gives (Option.some.inj (e n le_rfl) ▸ h) fun E => as_if_cbrt_cr_text E x

theorem rsqrt (x : W64) : Gives .d (txt% "@as_if_rsqrt_cr") [.d x] (Right ⟨0#64, nan, fun x y =>
    if x = 0#64 then y = inf else if x = 0x8000000000000000#64 then y = minf
    else if 2^63 ≤ x.toNat then y = nan else 0 < real64 x ∧ Nearest64 (1/√(real64 x)) y⟩ x) := by
  obtain ⟨y, ⟨n, e⟩, h⟩ := rsqrt_total x
  exact gives (Option.some.inj (e n le_rfl) ▸ h) fun E => as_if_rsqrt_cr_text E x

/-! `exp`, `exp2`, `exp10`, `log`, `log2` and `log10` have two texts. `_1` takes one more step than
`_0`. -/

theorem exp (x : W64) :
    Flagged .d (txt% "@as_if_exp_cr_0") [.d x] (Right Spec.exp x) :=
  flagged (Spec.exp_holds x) (fun n m h => Fuel.as_if_exp_cr n m h x) fun E =>
    as_if_exp_cr_0_text E x

theorem exp_1 (x : W64) :
    Flagged .d (txt% "@as_if_exp_cr_1") [.d x] (Right Spec.exp x) :=
  flagged (Spec.exp_holds x) (fun n m h => Fuel.as_if_exp_cr n m h x) fun E =>
    as_if_exp_cr_1_text E x

theorem exp2 (x : W64) :
    Flagged .d (txt% "@as_if_exp2_cr_0") [.d x] (Right Spec.exp2 x) :=
  flagged (Spec.exp2_holds x) (fun n m h => Fuel.as_if_exp2_cr n m h x) fun E =>
    as_if_exp2_cr_0_text E x

theorem exp2_1 (x : W64) :
    Flagged .d (txt% "@as_if_exp2_cr_1") [.d x] (Right Spec.exp2 x) :=
  flagged (Spec.exp2_holds x) (fun n m h => Fuel.as_if_exp2_cr n m h x) fun E =>
    as_if_exp2_cr_1_text E x

theorem exp10 (x : W64) :
    Flagged .d (txt% "@as_if_exp10_cr_0") [.d x] (Right Spec.exp10 x) :=
  flagged (Spec.exp10_holds x) (fun n m h => Fuel.as_if_exp10_cr n m h x) fun E =>
    as_if_exp10_cr_0_text E x

theorem exp10_1 (x : W64) :
    Flagged .d (txt% "@as_if_exp10_cr_1") [.d x] (Right Spec.exp10 x) :=
  flagged (Spec.exp10_holds x) (fun n m h => Fuel.as_if_exp10_cr n m h x) fun E =>
    as_if_exp10_cr_1_text E x

theorem expm1 (x : W64) :
    Flagged .d (txt% "@as_if_expm1_cr_0") [.d x] (Right Spec.expm1 x) :=
  flagged (Spec.expm1_holds x) (fun n m h => Fuel.as_if_expm1_cr n m h x) fun E =>
    as_if_expm1_cr_0_text E x

theorem sinh (x : W64) :
    Flagged .d (txt% "@as_if_sinh_cr_0") [.d x] (Right Spec.sinh x) :=
  flagged (Spec.sinh_holds x) (fun n m h => Fuel.as_if_sinh_cr n m h x) fun E =>
    as_if_sinh_cr_0_text E x

theorem cosh (x : W64) :
    Flagged .d (txt% "@as_if_cosh_cr_0") [.d x] (Right Spec.cosh x) :=
  flagged (Spec.cosh_holds x) (fun n m h => Fuel.as_if_cosh_cr n m h x) fun E =>
    as_if_cosh_cr_0_text E x

theorem tanh (x : W64) :
    Flagged .d (txt% "@as_if_tanh_cr_0") [.d x] (Right Spec.tanh x) :=
  flagged (Spec.tanh_holds x) (fun n m h => Fuel.as_if_tanh_cr n m h x) fun E =>
    as_if_tanh_cr_0_text E x

theorem log (x : W64) :
    Flagged .d (txt% "@as_if_log_cr_0") [.d x] (Right Spec.log x) :=
  flagged (Spec.log_holds x) (fun n m h => Fuel.as_if_log_cr n m h x) fun E =>
    as_if_log_cr_0_text E x

theorem log_1 (x : W64) :
    Flagged .d (txt% "@as_if_log_cr_1") [.d x] (Right Spec.log x) :=
  flagged (Spec.log_holds x) (fun n m h => Fuel.as_if_log_cr n m h x) fun E =>
    as_if_log_cr_1_text E x

theorem log2 (x : W64) :
    Flagged .d (txt% "@as_if_log2_cr_0") [.d x] (Right Spec.log2 x) :=
  flagged (Spec.log2_holds x) (fun n m h => Fuel.as_if_log2_cr n m h x) fun E =>
    as_if_log2_cr_0_text E x

theorem log2_1 (x : W64) :
    Flagged .d (txt% "@as_if_log2_cr_1") [.d x] (Right Spec.log2 x) :=
  flagged (Spec.log2_holds x) (fun n m h => Fuel.as_if_log2_cr n m h x) fun E =>
    as_if_log2_cr_1_text E x

theorem log10 (x : W64) :
    Flagged .d (txt% "@as_if_log10_cr_0") [.d x] (Right Spec.log10 x) :=
  flagged (Spec.log10_holds x) (fun n m h => Fuel.as_if_log10_cr n m h x) fun E =>
    as_if_log10_cr_0_text E x

theorem log10_1 (x : W64) :
    Flagged .d (txt% "@as_if_log10_cr_1") [.d x] (Right Spec.log10 x) :=
  flagged (Spec.log10_holds x) (fun n m h => Fuel.as_if_log10_cr n m h x) fun E =>
    as_if_log10_cr_1_text E x

theorem log1p (x : W64) :
    Flagged .d (txt% "@as_if_log1p_cr_0") [.d x] (Right Spec.log1p x) :=
  flagged (Spec.log1p_holds x) (fun n m h => Fuel.as_if_log1p_cr n m h x) fun E =>
    as_if_log1p_cr_0_text E x

theorem sin (x : W64) :
    Flagged .d (txt% "@as_if_sin_cr_0") [.d x] (Right Spec.sin x) :=
  flagged (Spec.sin_holds x) (fun n m h => Fuel.as_if_sin_cr n m h x) fun E =>
    as_if_sin_cr_0_text E x

theorem cos (x : W64) :
    Flagged .d (txt% "@as_if_cos_cr_0") [.d x] (Right Spec.cos x) :=
  flagged (Spec.cos_holds x) (fun n m h => Fuel.as_if_cos_cr n m h x) fun E =>
    as_if_cos_cr_0_text E x

theorem tan (x : W64) :
    Flagged .d (txt% "@as_if_tan_cr_0") [.d x] (Right Spec.tan x) :=
  flagged (Spec.tan_holds x) (fun n m h => Fuel.as_if_tan_cr n m h x) fun E =>
    as_if_tan_cr_0_text E x

theorem sinpi (x : W64) :
    Flagged .d (txt% "@as_if_sinpi_cr_0") [.d x] (Right Spec.sinpi x) :=
  flagged (Spec.sinpi_holds x) (fun n m h => Fuel.as_if_sinpi_cr n m h x) fun E =>
    as_if_sinpi_cr_0_text E x

theorem cospi (x : W64) :
    Flagged .d (txt% "@as_if_cospi_cr_0") [.d x] (Right Spec.cospi x) :=
  flagged (Spec.cospi_holds x) (fun n m h => Fuel.as_if_cospi_cr n m h x) fun E =>
    as_if_cospi_cr_0_text E x

theorem tanpi (x : W64) :
    Flagged .d (txt% "@as_if_tanpi_cr_0") [.d x] (Right Spec.tanpi x) :=
  flagged (Spec.tanpi_holds x) (fun n m h => Fuel.as_if_tanpi_cr n m h x) fun E =>
    as_if_tanpi_cr_0_text E x

theorem asin (x : W64) :
    Flagged .d (txt% "@as_if_asin_cr_0") [.d x] (Right Spec.asin x) :=
  flagged (Spec.asin_holds x) (fun n m h => Fuel.as_if_asin_cr n m h x) fun E =>
    as_if_asin_cr_0_text E x

theorem acos (x : W64) :
    Flagged .d (txt% "@as_if_acos_cr_0") [.d x] (Right Spec.acos x) :=
  flagged (Spec.acos_holds x) (fun n m h => Fuel.as_if_acos_cr n m h x) fun E =>
    as_if_acos_cr_0_text E x

theorem atan (x : W64) :
    Flagged .d (txt% "@as_if_atan_cr_0") [.d x] (Right Spec.atan x) :=
  flagged (Spec.atan_holds x) (fun n m h => Fuel.as_if_atan_cr n m h x) fun E =>
    as_if_atan_cr_0_text E x

theorem asinpi (x : W64) :
    Flagged .d (txt% "@as_if_asinpi_cr_0") [.d x] (Right Spec.asinpi x) :=
  flagged (Spec.asinpi_holds x) (fun n m h => Fuel.as_if_asinpi_cr n m h x) fun E =>
    as_if_asinpi_cr_0_text E x

theorem acospi (x : W64) :
    Flagged .d (txt% "@as_if_acospi_cr_0") [.d x] (Right Spec.acospi x) :=
  flagged (Spec.acospi_holds x) (fun n m h => Fuel.as_if_acospi_cr n m h x) fun E =>
    as_if_acospi_cr_0_text E x

theorem atanpi (x : W64) :
    Flagged .d (txt% "@as_if_atanpi_cr_0") [.d x] (Right Spec.atanpi x) :=
  flagged (Spec.atanpi_holds x) (fun n m h => Fuel.as_if_atanpi_cr n m h x) fun E =>
    as_if_atanpi_cr_0_text E x

theorem asinh (x : W64) :
    Flagged .d (txt% "@as_if_asinh_cr_0") [.d x] (Right Spec.asinh x) :=
  flagged (Spec.asinh_holds x) (fun n m h => Fuel.as_if_asinh_cr n m h x) fun E =>
    as_if_asinh_cr_0_text E x

theorem acosh (x : W64) :
    Flagged .d (txt% "@as_if_acosh_cr_0") [.d x] (Right Spec.acosh x) :=
  flagged (Spec.acosh_holds x) (fun n m h => Fuel.as_if_acosh_cr n m h x) fun E =>
    as_if_acosh_cr_0_text E x

theorem atanh (x : W64) :
    Flagged .d (txt% "@as_if_atanh_cr_0") [.d x] (Right Spec.atanh x) :=
  flagged (Spec.atanh_holds x) (fun n m h => Fuel.as_if_atanh_cr n m h x) fun E =>
    as_if_atanh_cr_0_text E x

end One

namespace Pairs

/-! ## Two and three words -/

theorem fmod (x y : W64) : Gives .d (txt% "@as_if_fmod_cr") [.d x, .d y] (Spec.Fmod x y) :=
  gives (Spec.fmod_holds x y) fun E => as_if_fmod_cr_text E x y

theorem fma (x y z : W64) : Gives .d (txt% "@as_if_fma_cr") [.d x, .d y, .d z] (Spec.Fma x y z) :=
  gives (Spec.fma_holds x y z) fun E => as_if_fma_cr_text E x y z

theorem hypot (x y : W64) : Gives .d (txt% "@as_if_hypot_cr") [.d x, .d y] (Spec.Hypot x y) :=
  gives (Spec.hypot_holds x y) fun E => as_if_hypot_cr_text E x y

theorem pow (x y : W64) :
    Flagged .d (txt% "@as_if_pow_cr_0") [.d x, .d y] (Spec.Pow x y) :=
  flagged (Spec.pow_holds x y) (fun n m h => Fuel.as_if_pow_cr n m h x y) fun E =>
    as_if_pow_cr_0_text E x y

theorem atan2 (y x : W64) :
    Flagged .d (txt% "@as_if_atan2_cr_0") [.d y, .d x] (Spec.Atan2 y x) :=
  flagged (Spec.atan2_holds y x) (fun n m h => Fuel.as_if_atan2_cr n m h y x) fun E =>
    as_if_atan2_cr_0_text E y x

theorem fmodf (x y : W) : Gives .w (txt% "@as_if_fmodf_cr") [.w x, .w y] (Spec.Fmodf x y) :=
  gives (Spec.fmodf_holds x y) fun E => as_if_fmodf_cr_text E x y

theorem fmaf (x y z : W) : Gives .w (txt% "@as_if_fmaf_cr") [.w x, .w y, .w z] (Spec.Fmaf x y z) :=
  gives (Spec.fmaf_holds x y z) fun E => as_if_fmaf_cr_text E x y z

theorem hypotf (x y : W) : Gives .w (txt% "@as_if_hypotf_cr") [.w x, .w y] (Spec.Hypotf x y) :=
  gives (Spec.hypotf_holds x y) fun E => as_if_hypotf_cr_text E x y

theorem powf (x y : W) :
    Flagged .w (txt% "@as_if_powf_cr_0") [.w x, .w y] (Spec.Powf x y) :=
  flagged (Spec.powf_holds x y) (fun n m h => Fuel.as_if_powf_cr n m h x y) fun E =>
    as_if_powf_cr_0_text E x y

theorem atan2f (y x : W) :
    Flagged .w (txt% "@as_if_atan2f_cr_0") [.w y, .w x] (Spec.Atan2f y x) :=
  flagged (Spec.atan2f_holds y x) (fun n m h => Fuel.as_if_atan2f_cr n m h y x) fun E =>
    as_if_atan2f_cr_0_text E y x

end Pairs

end AsIfReal.TPU64
