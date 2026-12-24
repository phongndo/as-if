import AsIf.Machine.Link
import AsIf.X86.Calls64
import AsIf.Machine.Math64.Pow

/-! The functions behind `pow` and `powf` in the image for x86-64 Linux. -/

namespace AsIf.X86.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

lift_program Parity32 (X64.cfg []) Calls64.asif_m64_parity32 100

theorem parity32 {E : Env} {Ab : State → Prop} :
    X64.Fn E Ab (Math64.parity32 Calls64.asif_m64_parity32) := by
  refine X64.fn_of Parity32.prog_eq Parity32.checks nofun ?_
  machine_goal [u]
  rw [Math64.ult_lit (by decide), Math64.ult_lit (by decide)]
  refine ⟨fun h => ⟨?_, BitVec.isLt _⟩, fun h => ⟨fun g => ⟨?_, BitVec.isLt _⟩,
    fun g => ⟨?_, BitVec.isLt _⟩⟩⟩
  · exact (Math64.parity32_small (of_decide_eq_true h)).symm
  · have h := Nat.not_lt.mp (of_decide_eq_false h)
    obtain ⟨b, e⟩ := Math64.parity32_middle h (of_decide_eq_true g)
    rw [e, Math64.parity32_word]
    generalize 150#32 - lo u >>> 23 = s at b
    rw [Math64.and_31 (by omega), Nat.mod_eq_of_lt (by omega : s.toNat < 64),
      Math64.byte_ult (n := 32) (by omega) (by decide), Bool.cond_true,
      Math64.mask_up (by omega), up_and, up_beq_lit _ _ (by decide), lo_shr_up]
  · exact (Math64.parity32_large (Nat.not_lt.mp (of_decide_eq_false g))).symm

lift_program Parity64 (X64.cfg []) Calls64.asif_m64_parity64 100

theorem parity64 {E : Env} {Ab : State → Prop} :
    X64.Fn E Ab (Math64.parity64 Calls64.asif_m64_parity64) := by
  refine X64.fn_of Parity64.prog_eq Parity64.checks nofun ?_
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
    rw [Nat.mod_eq_of_lt (by omega : s.toNat < 64),
      Math64.byte_ult (n := 64) (by omega) (by decide),
      Bool.cond_true]
  · exact (Math64.parity64_large (by have := of_decide_eq_false g; omega)).symm

end AsIf.X86.Machine64
