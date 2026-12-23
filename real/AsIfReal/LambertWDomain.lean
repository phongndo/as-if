import AsIfReal.Nearest
import AsIfReal.LambertWFun
import AsIf.MathCore.LambertWMain

/-!
The domain of `lambert_w0f`. The C code compares words with `0x3ebc5ab2`. No binary32 number lies
between `-1/e` and that cutoff, so the test is exactly `-exp (-1) ≤ x`.
-/

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real

set_option maxRecDepth 10000

namespace LambertW

/-- The two words around `1/e`. -/
theorem edge_values : (value F.n 0x3ebc5ab1 : ℝ)/2^149 < 0.36787944116 ∧
    0.3678794412 < (value F.n 0x3ebc5ab2 : ℝ)/2^149 := by
  rw [show value F.n 0x3ebc5ab1 = 0xbc5ab1*2^124 by decide +kernel,
    show value F.n 0x3ebc5ab2 = 0xbc5ab2*2^124 by decide +kernel]
  constructor <;> norm_num

theorem domain_iff {x : BitVec 32} (fx : finite x) :
    -exp (-1) ≤ real x ↔ x.toNat < 0xbebc5ab2 := by
  have lt := x.isLt
  have fin : x.toNat % 2^31 < 0x7f800000 := by
    have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
  have T : (0:ℝ) < 2^149 := by positivity
  have e1 := exp_neg_one_gt_d9
  have e2 := exp_neg_one_lt_d9
  obtain ⟨v1, v2⟩ := edge_values
  have mono {i j : ℕ} (h : i ≤ j) : (value F.n i : ℝ)/2^149 ≤ (value F.n j : ℝ)/2^149 := by
    have : value F.n i ≤ value F.n j := value_le.mpr h
    have : (value F.n i : ℝ) ≤ value F.n j := by exact_mod_cast this
    gcongr
  by_cases s : 2^31 ≤ x.toNat
  · have r : real x = -((value F.n (x.toNat % 2^31) : ℝ)/2^149) := by
      unfold real; rw [val_signed, ite_eq_left s]; push_cast; ring
    rw [r]
    constructor
    · intro h
      by_contra n
      have := mono (show 0x3ebc5ab2 ≤ x.toNat % 2^31 by omega)
      linarith
    · intro h
      have := mono (show x.toNat % 2^31 ≤ 0x3ebc5ab1 by omega)
      linarith
  · have r : real x = (value F.n (x.toNat % 2^31) : ℝ)/2^149 := by
      unfold real; rw [val_signed, ite_eq_right s]; push_cast; ring
    have p : (0:ℝ) ≤ real x := by rw [r]; positivity
    exact ⟨fun _ => by omega, fun _ => by linarith [exp_pos (-1)]⟩

end LambertW

/-- Every finite input below `-1/e`, where `w * e^w = x` has no real solution, gives a NaN. -/
theorem lambert_w0f_below {x : BitVec 32} (fx : finite x) (h : real x < -exp (-1)) :
    as_if_lambert_w0f_cr x = 0x7fc00000#32 := by
  have n := (LambertW.domain_iff fx).not.mp (not_le.mpr h)
  have lt := x.isLt
  have fin : x.toNat % 2^31 < 0x7f800000 := by
    have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
  exact Lam.of_low (by omega) (by omega)

end AsIfReal
