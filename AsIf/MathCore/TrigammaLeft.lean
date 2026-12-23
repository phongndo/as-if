import AsIf.MathCore.TrigammaMain
import AsIf.MathCore.SinpiReduce
import AsIf.MathCore.RsqrtTools

/-! `as_if_trigammaf_cr` for negative inputs: the reflection, and the poles. -/

namespace AsIf.Trigamma
open MathCore EFT EFT.Lane Alg Grid

set_option Elab.async false

/-- `sin (π*w)` for `0 < w ≤ 1/2`. -/
def sineOf (w : W) : DF :=
  (cond (fle w 0x3e800000#32) (asif_mc_sincos_reduced (asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ w))
    (asif_mc_sincos_reduced (asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ (fsub 0x3f000000#32 w))).swap).1

/-- `(π/sin (π*r))^2` for `|r| ≤ 1/2`. -/
def cscOf (r : W) : DF :=
  let q := asif_df_div ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ (sineOf (fabsf r))
  asif_df_mul q q

/-- The pair for `x < 0`. -/
def left (x : W) : DF :=
  let p := asif_trigamma_ge1_df (asif_df_2sum 0x3f800000#32 (fneg x))
  asif_df_add (cscOf (fsub x (rintf x))) ⟨fneg p.hi, fneg p.lo⟩

theorem left_eq {x : W} (s : 2^31 ≤ x.toNat) (lo : 0x34800000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x4b000000)
    (soft : x ∉ hardWords) : as_if_trigammaf_cr x =
      cond (feq (fsub x (rintf x)) 0#32) 0x7f800000#32 (fadd (left x).hi (left x).lo) := by
  rw [next_eq ⟨by omega, by omega, fun _ => hi⟩ soft]
  unfold next left cscOf sineOf
  dsimp only
  rw [mag_ult_f (by simp; omega), cond_f, sign_test, decide_eq_true s, Bool.not_true, cond_f]
  cases feq (fsub x (rintf x)) 0#32
  · cases fle (fabsf (fsub x (rintf x))) 0x3e800000#32 <;> rfl
  · rfl

/-- No input of the table is a pole. -/
theorem hard_regular :
    (hardWords.all fun w => !(decide (val w < 0) && decide (val w % 2^149 = 0))) = true := by decide +kernel

/-- At the negative integers the function returns infinity. -/
theorem of_pole {x : W} (f : finite x) (neg : val x < 0) (int : val x % 2^149 = 0) :
    as_if_trigammaf_cr x = 0x7f800000#32 := by
  have soft : x ∉ hardWords := fun mem => by
    have := List.all_eq_true.mp hard_regular x mem
    rw [decide_eq_true neg, decide_eq_true int] at this
    cases this
  have c := val_code x
  have s : 2^31 ≤ x.toNat := Nat.le_of_not_lt fun h => by
    have := c.2.1 (by omega)
    omega
  have hf : x.toNat % 2^31 < 0x7f800000 := by have := f; unfold finite at this; rwa [F_sign, F_inf] at this
  by_cases big : 0x4b000000 ≤ x.toNat % 2^31
  · exact of_left s big hf
  have big := Nat.lt_of_not_le big
  have up : (val x).natAbs < 2^172 := by
    rw [c.1]
    exact Nat.lt_of_lt_of_eq (value_strict big) (by decide +kernel)
  have lo : 0x34800000 ≤ x.toNat % 2^31 := Nat.le_of_not_lt fun h => by
    have := value_strict h
    rw [← c.1, show value F.n 0x34800000 = 2^127 by decide +kernel] at this
    omega
  rw [left_eq s lo big soft]
  obtain ⟨n, fn, en, -, b1, b2⟩ := Sincos.rint_large f (by omega)
  have e : val (rintf x) = val x := by rw [en]; omega
  obtain ⟨fr, er⟩ := fsub_exact f fn (by rw [e, Int.sub_self]; exact Fits.zero F)
  rw [e, Int.sub_self] at er
  have : feq (fsub x (rintf x)) 0#32 = true := by
    rw [feq_eq fr (by unfold finite; decide +kernel), er]; decide +kernel
  rw [this, cond_t]

end AsIf.Trigamma
