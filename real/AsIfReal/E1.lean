import AsIfReal.E1Last
import AsIf.MathCore.E1All

/-!
`as_if_e1f_cr`, the exponential integral `E_1(x) = ∫_x^∞ e^-t/t dt`, is correctly rounded. The two theorems cover every
32-bit input.
-/

namespace AsIfReal
open AsIf AsIf.E1 AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real

set_option maxRecDepth 10000

/-- **`as_if_e1f_cr` is correctly rounded.** `E1 x` is the integral of `e^-t/t` over `(x, ∞)`, which exists for `x > 0`
(`E1.integrable`). For every positive finite input the result is the binary32 number nearest to it, ties to even. -/
theorem e1f_correct {x : BitVec 32} (fx : finite x) (pos : 0 < real x) : Rounds (E1 (real x)) (as_if_e1f_cr x) := by
  refine .inl ⟨E1.pos pos, ?_⟩
  have fin : x.toNat % 2^31 < 0x7f800000 := by
    have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
  have small : x.toNat < 2^31 := by
    by_contra c
    have v : val x = -(value F.n (x.toNat % 2^31) : Int) := by rw [val_signed, ite_eq_left (not_lt.mp c)]
    have : real x ≤ 0 := by
      unfold real; rw [v]; push_cast
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by positivity)
    linarith
  rw [Nat.mod_eq_of_lt small] at fin
  have ne : 0 < x.toNat := by
    by_contra c
    have z : x.toNat = 0 := by omega
    have r := E1.real_code fin
    rw [z, show value F.n 0 = 0 by decide +kernel] at r
    norm_num at r
    linarith
  by_cases far : 0x42c80000 ≤ x.toNat
  · rw [of_far far (by omega)]
    refine E1.far_rounds ?_
    rw [E1.real_code fin]
    have h : value F.n 0x42c80000 ≤ value F.n x.toNat := value_le.mpr far
    rw [show value F.n 0x42c80000 = 100*2^149 by decide +kernel] at h
    have h : (100:ℝ)*2^149 ≤ value F.n x.toNat := by exact_mod_cast h
    rw [le_div_iff₀ (by positivity)]; exact h
  by_cases low : x.toNat ≤ 0x3fa00000
  · exact E1.low_rounds facts ne low
  · exact E1.up_rounds facts (by omega) (by omega)

/-- The remaining inputs. Both zeros give `+∞`, and `+∞` gives `+0`. A negative input, where the integral diverges, and
`-∞` give a NaN, and so does a NaN. -/
theorem e1f_special : as_if_e1f_cr 0x00000000#32 = 0x7f800000#32 ∧ as_if_e1f_cr 0x80000000#32 = 0x7f800000#32 ∧
    as_if_e1f_cr 0x7f800000#32 = 0x00000000#32 ∧ as_if_e1f_cr 0xff800000#32 = 0x7fc00000#32 ∧
    (∀ x : BitVec 32, finite x → real x < 0 → as_if_e1f_cr x = 0x7fc00000#32) ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_e1f_cr x).toNat % 2^31 := by
  refine ⟨of_zero (by decide), of_zero (by decide), of_far (by decide) (by decide), of_negative (by decide) (by decide),
    fun x fx h => ?_, fun x h => ?_⟩
  · have fin : x.toNat % 2^31 < 0x7f800000 := by
      have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
    have lt := x.isLt
    have big : 2^31 < x.toNat := by
      by_contra c
      have r0 : 0 ≤ real x := by
        by_cases e : x.toNat = 2^31
        · have v : val x = 0 := by
            rw [val_signed, ite_eq_left (by omega), e, show value F.n (2^31 % 2^31) = 0 by decide +kernel]; rfl
          unfold real; rw [v]; simp
        · rw [Nat.mod_eq_of_lt (by omega)] at fin
          rw [E1.real_code fin]; positivity
      linarith
    exact of_negative big (by omega)
  · rw [of_nan h]
    change 0x7f800000 < (add x x).toNat % 2^31
    have nan : Fused.read F x.toNat = .nan := by
      unfold Fused.read
      rw [F_sign, F_inf]
      exact ite_eq_left h
    unfold add
    rw [nan]
    decide +kernel

end AsIfReal
