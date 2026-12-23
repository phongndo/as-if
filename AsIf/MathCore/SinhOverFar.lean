import AsIf.MathCore.SinhOverMain
import AsIf.MathCore.Coshm1Far
import AsIf.MathCore.SinhOverPair

/-! The error of a pair divided by a word, the last step of `as_if_sinh_over_xf_cr` before the scaling. -/

namespace AsIf.SinhOver
open MathCore Real32 Model EFT EFT.Lane Tanpi Grid Hyp

set_option exponentiation.threshold 500

/-- **The quotient** of a pair by a word. -/
theorem over_near {v : DF} {a : W} (p : Exp.Pair v.hi v.lo) (fa : finite a) (a0 : 1/2^10 ≤ rv a) (a1 : rv a ≤ 2^10)
    (h1 : 1/2^10 ≤ rv v.hi) (h2 : rv v.hi ≤ 2^10) :
    Exp.Pair (asif_df_div v ⟨a, 0#32⟩).hi (asif_df_div v ⟨a, 0#32⟩).lo ∧
      Within ((rv (asif_df_div v ⟨a, 0#32⟩).hi + rv (asif_df_div v ⟨a, 0#32⟩).lo)*rv a - (rv v.hi + rv v.lo))
        (rv v.hi/2^44) := by
  have z : finite 0#32 ∧ val 0#32 = 0 := ⟨by unfold finite; decide, by decide +kernel⟩
  have zr : rv 0#32 = 0 := by decide +kernel
  have hy : Within (rv a) (2^20) := by constructor <;> grind
  have away : 1/2^40 ≤ rv a ∨ rv a ≤ -(1/2^40) := .inl (by grind)
  have lb : 2^24*(val (0#32 : W)).natAbs ≤ (val a).natAbs := by rw [z.2]; exact Nat.zero_le _
  have r := div_near (b := ⟨a, 0#32⟩) p.hi p.lo fa z.1 p.ratio lb (.inl rfl) (by grind) (by grind) hy away
  have q := Quot.div_pair (b := ⟨a, 0#32⟩) p.hi p.lo fa z.1 p.ratio lb (.inl rfl) (by grind) (by grind) hy away
  dsimp only at r
  rw [zr, Rat.add_zero] at r
  exact ⟨q, r.2.2⟩

end AsIf.SinhOver
