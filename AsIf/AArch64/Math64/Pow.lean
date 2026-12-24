import AsIf.Machine.Link
import AsIf.AArch64.Calls64
import AsIf.Machine.Math64.Pow

/-! The functions behind `pow` and `powf` in the image for AArch64 macOS. -/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

lift_program Parity32 (A64.cfg []) Calls64.asif_m64_parity32 100

theorem parity32 {E : Env} {Ab : State → Prop} :
    A64.Fn E Ab (Math64.parity32 Calls64.asif_m64_parity32) := by
  refine A64.fn_of Parity32.prog_eq Parity32.checks nofun ?_
  machine_goal [u]
  rw [Math64.ult_lit (by decide), Math64.ult_lit (by decide), Math64.shr32_toNat]
  refine ⟨fun h => ⟨?_, BitVec.isLt _⟩, fun h => ⟨fun g => ⟨?_, BitVec.isLt _⟩,
    fun g => ⟨?_, BitVec.isLt _⟩⟩⟩
  · exact (Math64.parity32_small (by have := of_decide_eq_true h; omega)).symm
  · have h := of_decide_eq_false h
    have g := of_decide_eq_true g
    obtain ⟨b, e⟩ := Math64.parity32_middle (u := lo u) (by omega) (by omega)
    rw [e, Math64.parity32_word]
    generalize 150#32 - lo u >>> 23 = s at b
    rw [Math64.and_31 (by omega), Nat.mod_eq_of_lt (by omega : s.toNat < 64),
      Math64.mask_ones32 (by omega), up_and, up_beq_lit _ _ (by decide), lo_shr_up]
  · exact (Math64.parity32_large (by have := of_decide_eq_false g; omega)).symm

lift_program Parity64 (A64.cfg []) Calls64.asif_m64_parity64 100

theorem parity64 {E : Env} {Ab : State → Prop} :
    A64.Fn E Ab (Math64.parity64 Calls64.asif_m64_parity64) := by
  refine A64.fn_of Parity64.prog_eq Parity64.checks nofun ?_
  machine_goal [u]
  rw [Math64.ult_lit (by decide), Math64.ult_lit (by decide), Math64.shr64_toNat,
    Math64.shr64_toNat]
  refine ⟨fun h => ⟨?_, BitVec.isLt _⟩, fun h => ⟨fun g => ⟨?_, BitVec.isLt _⟩,
    fun g => ⟨?_, BitVec.isLt _⟩⟩⟩
  · exact (Math64.parity64_small (by have := of_decide_eq_true h; omega)).symm
  · have h := of_decide_eq_false h
    have g := of_decide_eq_true g
    obtain ⟨b, e⟩ := Math64.parity64_middle (u := u) (by omega) (by omega)
    rw [e, Math64.parity64_word]
    generalize 0x433#32 - lo (u >>> 52) = s at b
    rw [Nat.mod_eq_of_lt (by omega : s.toNat < 64), Math64.mask_ones64 (by omega)]
  · exact (Math64.parity64_large (by have := of_decide_eq_false g; omega)).symm

end AsIf.AArch64.Machine64
