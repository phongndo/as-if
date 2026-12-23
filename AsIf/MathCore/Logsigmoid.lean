import AsIf.MathCore.SoftplusMain

/-! `as_if_logsigmoidf_cr` is `-softplus(-x)`. -/

namespace AsIf.Logsigmoid
open MathCore EFT EFT.Lane Grid

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) : as_if_logsigmoidf_cr x = fadd x x := by
  unfold as_if_logsigmoidf_cr
  dsimp only
  rw [Sigmoid1.nan_test, decide_eq_true h, cond_t]

theorem of_number {x : W} (h : x.toNat % 2^31 ≤ 0x7f800000) : as_if_logsigmoidf_cr x = fneg (as_if_softplusf_cr (fneg x)) := by
  unfold as_if_logsigmoidf_cr
  dsimp only
  rw [Sigmoid1.nan_test, decide_eq_false (by omega), cond_f]

/-- `fneg` flips the sign bit. -/
theorem flip (y : W) (h : y.toNat ≤ 0x7f800000) : 2^31 ≤ (fneg y).toNat ∧ fneg y &&& 0x7fffffff#32 = y := by
  have a : (fneg y).toNat % 2^31 = y.toNat % 2^31 := by
    have e : value F.n ((fneg y).toNat % 2^31) = value F.n (y.toNat % 2^31) := by
      rw [← (val_code (fneg y)).1, ← (val_code y).1, show val (fneg y) = -val y from neg_val y, Int.natAbs_neg]
    exact Nat.le_antisymm (value_le.mp (Nat.le_of_eq e)) (value_le.mp (Nat.le_of_eq e.symm))
  have b : 2^31 ≤ (fneg y).toNat := by
    have := (neg_zero_iff y).mpr (by rw [F_sign]; omega)
    rwa [F_sign] at this
  exact ⟨b, BitVec.eq_of_toNat_eq (by rw [mag_eq, a]; omega)⟩

end AsIf.Logsigmoid
