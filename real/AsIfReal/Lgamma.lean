import AsIfReal.LgammaAll

/-! # `lgammaf` is correctly rounded -/

namespace AsIfReal
namespace Lgamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Lgamma
open Real (log Gamma)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {x : AsIf.MathCore.W}

/-- The code at the poles below 0. -/
theorem pole_result (f : finite x) {n : ℕ} (hn : 0 < n) (e : real x = -(n:ℝ)) : as_if_lgammaf_cr x = 0x7f800000#32 := by
  have T : (0:ℝ) < 2^149 := by positivity
  have fin : x.toNat % 2^31 < 0x7f800000 := by have := f; unfold finite at this; rwa [F_sign, F_inf] at this
  have v : val x = -(n:ℤ)*2^149 := by
    unfold real at e; rw [div_eq_iff T.ne'] at e; exact_mod_cast e
  have s : 2^31 ≤ x.toNat := by
    by_contra c
    have := (val_code x).2.1 (by omega)
    omega
  have h1 : 0x3f800000 ≤ x.toNat % 2^31 := by
    by_contra c
    have a := value_strict (not_le.mp c)
    rw [← (val_code x).1, show value AsIf.EFT.Lane.F.n 0x3f800000 = 2^149 by decide +kernel, v] at a
    omega
  have soft : x ∉ hardWords := by
    intro h
    have t : (hardWords.all fun y => Nat.blt y.toNat (2^31) || !(decide (val y % 2^149 = 0))) = true := by decide +kernel
    have a : (Nat.blt x.toNat (2^31) || !(decide (val x % 2^149 = 0))) = true := List.all_eq_true.mp t x h
    have b : Nat.blt x.toNat (2^31) = false := by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; exact not_lt.mpr s
    rw [b, v, Int.mul_emod_left] at a
    exact absurd a (by decide)
  rw [next_eq (by omega) fin soft]
  unfold next
  rw [decide_eq_false (by omega), Bool.cond_false]
  by_cases b : x.toNat % 2^31 < 0x4b000000
  · have small : (val x).natAbs < 2^172 := by
      rw [(val_code x).1]
      calc value AsIf.EFT.Lane.F.n (x.toNat % 2^31) < value AsIf.EFT.Lane.F.n 0x4b000000 := value_strict b
        _ = 2^172 := by decide +kernel
    obtain ⟨g, r, -⟩ := AsIf.Lgamma.floor_word f small
    have fl : feq (AsIf.MathCore.floorf x) x = true := by
      rw [feq_eq g f, decide_eq_true_eq, r, v, Int.mul_ediv_cancel _ (by norm_num)]
    rw [AsIf.Alg.ule_mag_f (by simpa using b), Bool.cond_false, AsIf.Alg.ule_mag_t (by simpa using h1), fl, Bool.and_self, Bool.cond_true]
  · rw [AsIf.Alg.ule_mag_t (by simpa using not_lt.mp b), Bool.cond_true]

end Lgamma

open AsIf AsIf.MathCore AsIf.EFT.Lane Lgamma

set_option maxRecDepth 10000

/-- **`as_if_lgammaf_cr` is correctly rounded.** For every finite `x`, subnormal numbers included, that is not a pole of Gamma (0 or a negative
integer), the result is the binary32 number nearest to `log |Gamma x|`, ties to even. It is `+∞` when that rounds beyond the largest number,
which is so from `0x7c44af8e` on. At 1 and 2 the value is 0, and the result is `+0`. -/
theorem lgammaf_correct {x : BitVec 32} (fx : finite x) (np : ∀ n : ℕ, real x ≠ -(n:ℝ)) :
    ((real x = 1 ∨ real x = 2) ∧ as_if_lgammaf_cr x = 0#32) ∨ Rounds (Real.log |Real.Gamma (real x)|) (as_if_lgammaf_cr x) := by
  have fin : x.toNat % 2^31 < 0x7f800000 := by have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
  by_cases lim : x.toNat < 0x7c44af8e ∨ 2^31 ≤ x.toNat
  · rcases all_right fx np lim with h | h | h
    · exact .inr (hard_right h)
    · unfold isRoot at h
      rw [Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at h
      have h : x = 0x3f800000#32 ∨ x = 0x40000000#32 :=
        h.imp (fun h => BitVec.eq_of_toNat_eq (h.trans (by decide +kernel))) fun h => BitVec.eq_of_toNat_eq (h.trans (by decide +kernel))
      have r1 : val 0x3f800000#32 = 2^149 := by decide +kernel
      have r2 : val 0x40000000#32 = 2*2^149 := by decide +kernel
      left
      rcases h with rfl | rfl
      · exact ⟨.inl (by unfold real; rw [r1]; norm_num), of_one.1⟩
      · exact ⟨.inr (by unfold real; rw [r2]; norm_num), of_one.2⟩
    · exact .inr h
  · obtain ⟨a, b⟩ := over_right (x := x) (by omega) (by omega)
    right
    rw [a]
    have v := over_value.trans_le (over_mono (x := x) (by omega) (by omega))
    exact .inl ⟨(show (0:ℝ) < (2^25-1)*2^103 by norm_num).trans v, b⟩

/-- The poles, that is both zeros and the negative integers, both infinities, and from `0x7c44af8e` on all numbers give `+∞`. A NaN gives the
default NaN. -/
theorem lgammaf_special : as_if_lgammaf_cr 0#32 = 0x7f800000#32 ∧ as_if_lgammaf_cr 0x80000000#32 = 0x7f800000#32 ∧
    as_if_lgammaf_cr 0x7f800000#32 = 0x7f800000#32 ∧ as_if_lgammaf_cr 0xff800000#32 = 0x7f800000#32 ∧
    (∀ x : BitVec 32, finite x → ∀ n : ℕ, real x = -(n:ℝ) → as_if_lgammaf_cr x = 0x7f800000#32) ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → as_if_lgammaf_cr x = 0x7fc00000#32 := by
  refine ⟨of_zero (by decide), of_zero (by decide), of_infinity (by decide), of_infinity (by decide), fun x f n e => ?_, fun x h => of_nan h⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine of_zero ?_
    have T : (0:ℝ) < 2^149 := by positivity
    have v : val x = 0 := by
      unfold real at e; rw [div_eq_iff T.ne'] at e; simpa using e
    have a := (val_code x).1
    rw [v, Int.natAbs_zero] at a
    exact value_inj (a.symm.trans (by decide +kernel))
  · exact pole_result f hn e

end AsIfReal
