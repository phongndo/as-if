import AsIf.Machine.Math64.Atan2Ways
import AsIf.AArch64.Math64.Atan
import AsIf.AArch64.Math64.AtanAbove
import AsIf.AArch64.Math64.Round
import AsIf.AArch64.Math64.Div128

/-! The machine code of `atan2` on AArch64. -/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Range AsIf.Math64
open AsIf.Machine.Math64.Atan

lift_program Atan2Tiny (A64.cfg [Math64.udivti3 Calls64.__udivti3,
  Math64.nearest Calls64.asif_m64_nearest]) Calls64.asif_m64_atan2_tiny 200

theorem atan2_tiny {E : Env} {Ab : State → Prop} :
    A64.Fn E Ab (Math64.atan2_tiny Calls64.asif_m64_atan2_tiny) := by
  refine A64.fn_of Atan2Tiny.prog_eq Atan2Tiny.checks
    (List.forall_mem_cons.mpr ⟨udivti3.fn, List.forall_mem_singleton.mpr nearest⟩) ?_
  machine_goal [m, d, k]
  obtain ⟨h, h0, h1⟩ := hp
  refine ⟨fun z => ?_, atan2_tiny_goal h h0 h1 _ rfl⟩
  have := h.2.2.1
  rw [z] at this
  exact absurd this (by decide)

lift_program Atan2Angle (A64.cfg [Math64.regs Calls64.asif_m64_atan2_tiny,
  Math64.regs Calls64.asif_m64_atan_core, Math64.regs Calls64.asif_m64_dd_near,
  Math64.regs Calls64.asif_m64_atan2_near]) Calls64.asif_m64_atan2_angle 300

theorem atan2_angle {E : Env} {Ab : State → Prop} (P : Places) :
    A64.Fn E Ab (Math64.atan2_angle Calls64.asif_m64_atan2_angle) := by
  refine A64.fn_of (l := [Math64.atan2_tiny Calls64.asif_m64_atan2_tiny,
    Math64.atan_core Calls64.asif_m64_atan_core, Math64.dd_near Calls64.asif_m64_dd_near,
    Math64.atan2_near Calls64.asif_m64_atan2_near]) Atan2Angle.prog_eq Atan2Angle.checks
    (List.forall_mem_cons.mpr ⟨atan2_tiny, List.forall_mem_cons.mpr ⟨atan_core,
      List.forall_mem_cons.mpr ⟨dd_near,
        List.forall_mem_singleton.mpr (atan2_near AtanAbove.atan2)⟩⟩⟩) ?_
  machine_goal [m, d, k, left]
  obtain ⟨sig, hk, hl, e⟩ := hp
  simp only [big_shift, small_shift]
  refine ⟨fun h1 => ⟨fun h0 => ?_, fun h0 => ?_⟩, fun h1 =>
    (angle_big ((Bool.not_eq_false' _).mp h1)).symm⟩
  · have h1 := (Bool.not_eq_true' _).mp h1
    have h0 := (Bool.not_eq_true' _).mp h0
    rw [show m + up (lo k + 1022#32) <<< 52 = scaled m (lo k) from (scaled_eq h0 h1).symm]
    exact angle_goal P sig hl h1 h0 e
  · have t := angle_tiny (m := m) (d := d) (left := lo left) ((Bool.not_eq_true' _).mp h1)
      ((Bool.not_eq_false' _).mp h0)
    exact ⟨fun z => ⟨⟨sig, hk⟩, by rw [t, z]; rfl⟩, fun z => by rw [t, z]; rfl⟩

lift_program Atan2Cr (A64.cfg [Math64.regs Calls64.asif_m64_normalize,
  Math64.regs Calls64.asif_m64_atan2_angle]) Calls64.as_if_atan2_cr 300

theorem atan2 {E : Env} {Ab : State → Prop} (P : Places) :
    A64.Fn E Ab (Math64.binary as_if_atan2_cr Calls64.as_if_atan2_cr) := by
  refine A64.fn_of (l := [Math64.normalize Calls64.asif_m64_normalize,
    Math64.atan2_angle Calls64.asif_m64_atan2_angle]) Atan2Cr.prog_eq Atan2Cr.checks
    (List.forall_mem_cons.mpr ⟨normalize.fn, List.forall_mem_singleton.mpr
      (atan2_angle P)⟩) ?_
  machine_goal [y, x]
  obtain ⟨b, hb⟩ : ∃ b, y &&& 0x7fffffffffffffff#64 = b := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, x &&& 0x7fffffffffffffff#64 = a := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, BitVec.slt x 0#64 = s := ⟨_, rfl⟩
  simp only [hb, ha, special64_not, nan64_arm, not_left, Bool.cond_not, hs]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have p := (Bool.and_eq_true _ _).mp h
    exact atan2_number hb ha hs ((Bool.not_eq_true' _).mp p.2) ((Bool.not_eq_true' _).mp p.1) hp
  · have h : (special64 b || special64 a) = true := by
      rw [Bool.or_comm, ← Bool.not_eq_false', Bool.not_or]; exact h
    refine ⟨fun g => (dadd_comm ..).trans (atan2_nan hb ha hs h g).symm, fun g => ?_⟩
    have edge := atan2_edge hb ha hs h g
    refine ⟨fun c => ?_, fun c => ⟨fun z => ?_, fun z => ?_⟩⟩
    · rw [edge, limit_both s c]; exact sign64_arm _ _ (by cases s <;> rfl)
    · rw [edge, limit_axis s c ((Bool.or_comm ..).trans z)]
      exact sign64_arm _ _ (by cases s <;> rfl)
    · rw [edge, limit_half s c ((Bool.or_comm ..).trans z)]
      exact (sign_arm y _ (by decide)).trans (BitVec.or_comm ..)

end AsIf.AArch64.Machine64
