import AsIf.MathCore.Cut
import AsIf.MathCore.ExpNear

/-! The last scaling step of `tgammaf`, for a pair between `2^-69` and `2^81` of either sign. -/

namespace AsIf.Tgamma
open MathCore Real32 Fused EFT EFT.Lane Grid

set_option exponentiation.threshold 500

theorem scale_wide {h l k : W} {p q : Nat} (n : Exp.Pair h l) (lo : 2^80 ≤ (val h + val l).natAbs)
    (hi : (val h + val l).natAbs ≤ 2^230) (hk : k.toInt = (p:Int) - q) (k1 : -2^30 ≤ k.toInt)
    (k2 : k.toInt ≤ 2^30) : (asif_mc_scale_df_pow2 ⟨h, l⟩ k).toNat =
      round F (2^q) ((val h + val l).natAbs*2^p) + (if val h + val l < 0 then 2^31 else 0) := by
  have code : h.toNat = (if val h + val l < 0 then 2^31 else 0) + round F 1 (val h + val l).natAbs := by
    have := congrArg BitVec.toNat n.sum
    rw [show fadd h l = add h l from rfl, add_val n.hi n.lo, stored] at this
    rw [← this]
    unfold negative
    simp only [Format.pack]
    have ne : val h + val l ≠ 0 := by
      have : (0:Nat) < 2^80 := by decide
      omega
    by_cases s : val h + val l < 0
    · rw [ite_eq_left s, ite_eq_left (by simp [s])]; rfl
    · rw [ite_eq_right s, ite_eq_right (by simp [s, ne]), Nat.zero_add]
  have b := round_between (T := (val h + val l).natAbs) (b := 58*2^23) (c := 208*2^23)
    (by rw [value_fields (by decide)]; simp; omega) (by rw [value_fields (by decide)]; simp; omega)
    (by decide)
  rw [scale_spec n.hi n.lo n.sum (by split at code <;> omega) (by split at code <;> omega) hk k1 k2]
  split at code <;> rename_i s
  · rw [ite_eq_left s]; omega
  · rw [ite_eq_right s]; omega

end AsIf.Tgamma
