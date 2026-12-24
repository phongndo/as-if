import AsIf.Machine.Math64.AtanWays
import AsIf.AArch64.Math64.Atan
import AsIf.AArch64.Math64.AtanAbove
import AsIf.AArch64.Math64.Round

/-! The machine code of the public arc tangents on AArch64. -/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Range AsIf.Math64
open AsIf.Machine.Math64.Atan

lift_program AtanCr (A64.cfg [Math64.regs Calls64.asif_m64_atan_word,
  Math64.regs Calls64.asif_m64_dd_near, Math64.regs Calls64.asif_m64_atan2_near])
  Calls64.as_if_atan_cr 200

theorem atan {E : Env} {Ab : State → Prop} (P : Places) :
    A64.Fn E Ab (Math64.unary as_if_atan_cr Calls64.as_if_atan_cr) := by
  refine A64.fn_of (l := [Math64.atan_word Calls64.asif_m64_atan_word,
    Math64.dd_near Calls64.asif_m64_dd_near, Math64.atan2_near Calls64.asif_m64_atan2_near])
    AtanCr.prog_eq AtanCr.checks (List.forall_mem_cons.mpr ⟨atan_word, List.forall_mem_cons.mpr
      ⟨dd_near, List.forall_mem_singleton.mpr (atan2_near AtanAbove.atan2)⟩⟩) ?_
  machine_goal [x]
  obtain ⟨u, hu⟩ : ∃ u, x &&& 0x7fffffffffffffff#64 = u := ⟨_, rfl⟩
  simp only [hu]
  refine ⟨fun h1 => ⟨fun h0 => ?_, fun h0 => ?_⟩, fun h1 => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (atan_tiny_way hu ((below_3e4 hu).mp h0)).symm
  · have h1 := (below_437 hu).mp h1
    have h0 := Nat.not_lt.mp (mt (below_3e4 hu).mpr (Bool.eq_false_iff.mp h0))
    have fin := (P.atan u (Nat.le_trans (by decide) h0) h1).finite rfl
    refine ⟨h1, ⟨fin.hi, fin.lo⟩, fun s => ?_, fun s => ?_⟩
    · obtain ⟨e, l⟩ := atan_near_way hu h0 h1 s hp
      exact ⟨e, (BitVec.or_comm ..).trans l.symm⟩
    · exact (BitVec.or_comm ..).trans (atan_sure_way hu h0 h1 s).symm
  · have h1 := Nat.not_lt.mp (mt (below_437 hu).mpr (Bool.eq_false_iff.mp h1))
    exact (sign_arm x _ (by decide)).trans
      (atan_big_way hu h1 (Nat.le_of_lt_succ (ult_true.mp h))).symm
  · exact (atan_nan_way hu (ult_false.mp h)).symm

lift_program AtanpiCr (A64.cfg [Math64.regs Calls64.asif_m64_atanpi_tiny,
  Math64.regs Calls64.asif_m64_atan_word,
  Math64.regs Calls64.asif_m64_atan_half_turns,
  Math64.regs Calls64.asif_m64_dd_near,
  Math64.regs Calls64.asif_m64_atanpi_near])
  Calls64.as_if_atanpi_cr 300

theorem atanpi {E : Env} {Ab : State → Prop} (P : Places) :
    A64.Fn E Ab (Math64.unary as_if_atanpi_cr Calls64.as_if_atanpi_cr) := by
  refine A64.fn_of (l := [Math64.atanpi_tiny Calls64.asif_m64_atanpi_tiny,
    Math64.atan_word Calls64.asif_m64_atan_word,
    Math64.atan_half_turns Calls64.asif_m64_atan_half_turns,
    Math64.dd_near Calls64.asif_m64_dd_near,
    Math64.atanpi_near Calls64.asif_m64_atanpi_near])
    AtanpiCr.prog_eq AtanpiCr.checks (List.forall_mem_cons.mpr ⟨atanpi_tiny dd_code,
      List.forall_mem_cons.mpr ⟨atan_word,
      List.forall_mem_cons.mpr ⟨atan_half_turns,
      List.forall_mem_cons.mpr ⟨dd_near,
      List.forall_mem_singleton.mpr (atanpi_near AtanAbove.atanpi)⟩⟩⟩⟩) ?_
  machine_goal [x]
  rw [sign_arm x 0x3fd0000000000000#64 (by decide), sign_arm x 0x3fe0000000000000#64 (by decide)]
  exact atanpi_goal P rfl hp

end AsIf.AArch64.Machine64
