import AsIf.Machine.Math64.Asin
import AsIf.AArch64.Math64.Atan

/-! The machine code behind the arc sine and the arc cosine on AArch64. -/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Range AsIf.Math64
open AsIf.Machine.Math64.Atan

lift_program AcosNear (A64.cfg [Math64.regs Calls64.asif_m64_trig_above])
  Calls64.asif_m64_acos_near 200

theorem acos_near {E : Env} {Ab : State → Prop}
    (h : A64.Fn E Ab (Math64.trig_above Calls64.asif_m64_trig_above)) :
    A64.Fn E Ab (Math64.acos_near Calls64.asif_m64_acos_near) := by
  refine A64.fn_of (l := [Math64.trig_above Calls64.asif_m64_trig_above]) AcosNear.prog_eq
    AcosNear.checks (List.forall_mem_singleton.mpr h) ?_
  machine_goal [u, left, c]
  obtain ⟨e, l⟩ := near_limit (acos_near_eq u (lo left) c) (Math64.trig_above_mono ..) hp
  extract_lets x1 x2 x3 w4
  rw [show x3 = midArg c from midArg_arm rfl,
    show w4 = _ from midBits_61_arm rfl,
    show lo x2 = 0x433#32 - lo (u >>> 52) from lo_sub ..]
  exact ⟨e, l.symm⟩

lift_program AsinNear (A64.cfg [Math64.regs Calls64.asif_m64_trig_above])
  Calls64.asif_m64_asin_near 200

theorem asin_near {E : Env} {Ab : State → Prop}
    (h : A64.Fn E Ab (Math64.trig_above Calls64.asif_m64_trig_above)) :
    A64.Fn E Ab (Math64.asin_near Calls64.asif_m64_asin_near) := by
  refine A64.fn_of (l := [Math64.trig_above Calls64.asif_m64_trig_above]) AsinNear.prog_eq
    AsinNear.checks (List.forall_mem_singleton.mpr h) ?_
  machine_goal [u, c]
  obtain ⟨e, l⟩ := near_limit (asin_near_eq u c) (Math64.trig_above_mono ..) hp
  extract_lets x1 x2 x3 w4
  rw [show x3 = midArg c from midArg_arm rfl,
    show w4 = _ from midBits_61_arm rfl,
    show lo x2 = 0x433#32 - lo (u >>> 52) from lo_sub ..]
  exact ⟨e, l.symm⟩

lift_program AcospiNear (A64.cfg [Math64.regs Calls64.asif_m64_sinpi_above])
  Calls64.asif_m64_acospi_near 200

theorem acospi_near {E : Env} {Ab : State → Prop}
    (h : A64.Fn E Ab (Math64.sinpi_above Calls64.asif_m64_sinpi_above)) :
    A64.Fn E Ab (Math64.acospi_near Calls64.asif_m64_acospi_near) := by
  refine A64.fn_of (l := [Math64.sinpi_above Calls64.asif_m64_sinpi_above]) AcospiNear.prog_eq
    AcospiNear.checks (List.forall_mem_singleton.mpr h) ?_
  machine_goal [u, left, c]
  obtain ⟨e, l⟩ := near_limit (acospi_near_eq u (lo left) c) (Math64.sinpi_above_mono ..) hp
  extract_lets x1 x2 x3 w4 x5
  have a : x3 = midArg c := midArg_arm rfl
  rw [show x5 = bif lo left == 0#32 then x3 else 0x40000000000000#64 - x3 from rfl, a,
    show w4 = _ from midBits_10_arm rfl,
    show lo x2 = 0x433#32 - lo (u >>> 52) from lo_sub ..]
  exact ⟨e, l.symm⟩

lift_program AsinpiNear (A64.cfg [Math64.regs Calls64.asif_m64_sinpi_above])
  Calls64.asif_m64_asinpi_near 200

theorem asinpi_near {E : Env} {Ab : State → Prop}
    (h : A64.Fn E Ab (Math64.sinpi_above Calls64.asif_m64_sinpi_above)) :
    A64.Fn E Ab (Math64.asinpi_near Calls64.asif_m64_asinpi_near) := by
  refine A64.fn_of (l := [Math64.sinpi_above Calls64.asif_m64_sinpi_above]) AsinpiNear.prog_eq
    AsinpiNear.checks (List.forall_mem_singleton.mpr h) ?_
  machine_goal [u, c]
  obtain ⟨e, l⟩ := near_limit (asinpi_near_eq u c) (Math64.sinpi_above_mono ..) hp
  extract_lets x1 x2 x3 w4 w5
  rw [show x3 = midArg c from midArg_arm rfl,
    show w4 = _ from midBits_10_arm rfl]
  exact ⟨e, l.symm⟩

end AsIf.AArch64.Machine64
