import AsIfReal.Stirling
import AsIfReal.Hypot1
import AsIfReal.Exp
import AsIfReal.Softsign
import AsIf.MathCore.TrigammaLeft

/-! `trigammaf` next to 0, where the result overflows, at the poles, at the infinities and for NaN. -/

namespace AsIfReal
namespace Trigamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Trigamma Real
open AsIfReal.Softsign AsIfReal.Stirling

theorem trigamma_huge {x : ℝ} (h0 : x ≠ 0) (h : |x| ≤ 1/2^64) : 2^128 ≤ trigamma x := by
  have p : 0 < |x| := abs_pos.mpr h0
  have sq : 2^128 ≤ 1/x^2 := by
    rw [← sq_abs, le_div_iff₀ (by positivity)]
    calc (2:ℝ)^128*|x|^2 ≤ 2^128*(1/2^64)^2 := by gcongr
      _ = 1 := by norm_num
  have b := abs_le.mp h
  rcases lt_or_gt_of_ne h0 with n | n
  · rw [trigamma_low (by norm_num at *; linarith) n]
    have := trigamma_pos (x := 1 + x) (by norm_num at *; linarith)
    have : 0 ≤ 1/(1 + x)^2 := by positivity
    linarith
  · exact sq.trans (trigamma_pos n)

/-- Up to `2^-64` the result is infinite. -/
theorem least_correct {x : W} (nz : x.toNat % 2^31 ≠ 0) (h : x.toNat % 2^31 ≤ 0x1f800000) :
    Nearest (trigamma (real x)) (as_if_trigammaf_cr x) := by
  rw [of_tiny h]
  have c := (val_code x).1
  have up := value_le.mpr h
  have lo := value_strict (Nat.pos_of_ne_zero nz)
  rw [show value F.n 0x1f800000 = 2^85 by decide +kernel, ← c] at up
  rw [show value F.n 0 = 0 by decide +kernel, ← c] at lo
  refine nearest_top (trigamma_huge ?_ ?_)
  · unfold real
    have : (val x : ℝ) ≠ 0 := by exact_mod_cast (by omega : val x ≠ 0)
    positivity
  · unfold real
    have : |(val x : ℝ)| ≤ 2^85 := by rw [abs_int]; exact_mod_cast up
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), div_le_iff₀ (by positivity)]
    exact this.trans (by norm_num)

theorem pole_word {x : W} (f : finite x) (nz : x.toNat % 2^31 ≠ 0) {m : ℕ} (h : real x = -m) : as_if_trigammaf_cr x = 0x7f800000#32 := by
  have lo := value_strict (Nat.pos_of_ne_zero nz)
  rw [show value F.n 0 = 0 by decide +kernel, ← (val_code x).1] at lo
  have e : val x = -(m:ℤ)*2^149 := by
    unfold real at h
    rw [div_eq_iff (by positivity)] at h
    exact_mod_cast h
  exact of_pole f (by omega) (by rw [e]; exact Int.mul_emod_left _ _)

end Trigamma

open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane in
/-- The remaining inputs: the zeros and the other poles, the negative integers, give `+inf`; `+inf` gives 0; `-inf` and every
NaN give a NaN. -/
theorem trigammaf_special : as_if_trigammaf_cr 0#32 = 0x7f800000#32 ∧ as_if_trigammaf_cr 0x80000000#32 = 0x7f800000#32 ∧
    (∀ x : BitVec 32, finite x → (∃ m : ℕ, real x = -m) → as_if_trigammaf_cr x = 0x7f800000#32) ∧
    as_if_trigammaf_cr 0x7f800000#32 = 0#32 ∧ as_if_trigammaf_cr 0xff800000#32 = 0x7fc00000#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_trigammaf_cr x).toNat % 2^31 := by
  refine ⟨AsIf.Trigamma.of_tiny (by decide), AsIf.Trigamma.of_tiny (by decide), fun x f ⟨m, h⟩ => ?_, AsIf.Trigamma.of_infinity.1,
    AsIf.Trigamma.of_infinity.2, fun x h => ?_⟩
  · by_cases z : x.toNat % 2^31 = 0
    · exact AsIf.Trigamma.of_tiny (by omega)
    · exact Trigamma.pole_word f z h
  · rw [AsIf.Trigamma.of_nan h]
    exact Hypot1.nan_add h

end AsIfReal
