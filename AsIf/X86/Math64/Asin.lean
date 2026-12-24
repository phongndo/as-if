import AsIf.Machine.Math64.Asin
import AsIf.X86.Math64.Atan

/-! The machine code behind the arc sine and the arc cosine on x86-64. -/

namespace AsIf.X86.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Range AsIf.Math64
open AsIf.Machine.Math64.Atan

lift_program AcosNear (X64.cfg [Math64.regs Calls64.asif_m64_trig_above])
  Calls64.asif_m64_acos_near 200

theorem acos_near {E : Env} {Ab : State → Prop}
    (h : X64.Fn E Ab (Math64.trig_above Calls64.asif_m64_trig_above)) :
    X64.Fn E Ab (Math64.acos_near Calls64.asif_m64_acos_near) := by
  refine X64.fn_of (l := [Math64.trig_above Calls64.asif_m64_trig_above]) AcosNear.prog_eq
    AcosNear.checks (List.forall_mem_singleton.mpr h) ?_
  machine_goal [u, left, c]
  obtain ⟨e, l⟩ := near_limit (acos_near_eq u (lo left) c) (Math64.trig_above_mono ..) hp
  extract_lets x1 x2 x3 x4 w5 w6
  rw [show x4 = midArg c from midArg_x86 rfl,
    show w5 = _ from midBits_61_x86 rfl]
  exact ⟨e, (BitVec.add_comm ..).trans l.symm⟩

lift_program AsinNear (X64.cfg [Math64.regs Calls64.asif_m64_trig_above])
  Calls64.asif_m64_asin_near 200

theorem asin_near {E : Env} {Ab : State → Prop}
    (h : X64.Fn E Ab (Math64.trig_above Calls64.asif_m64_trig_above)) :
    X64.Fn E Ab (Math64.asin_near Calls64.asif_m64_asin_near) := by
  refine X64.fn_of (l := [Math64.trig_above Calls64.asif_m64_trig_above]) AsinNear.prog_eq
    AsinNear.checks (List.forall_mem_singleton.mpr h) ?_
  machine_goal [u, c]
  obtain ⟨e, l⟩ := near_limit (asin_near_eq u c) (Math64.trig_above_mono ..) hp
  extract_lets x1 x2 x3 x4 w5 w6
  rw [show x4 = midArg c from midArg_x86 rfl,
    show w5 = _ from midBits_61_x86 rfl]
  exact ⟨e, l.symm⟩

lift_program AcospiNear (X64.cfg [Math64.regs Calls64.asif_m64_sinpi_above])
  Calls64.asif_m64_acospi_near 200

theorem acospi_near {E : Env} {Ab : State → Prop}
    (h : X64.Fn E Ab (Math64.sinpi_above Calls64.asif_m64_sinpi_above)) :
    X64.Fn E Ab (Math64.acospi_near Calls64.asif_m64_acospi_near) := by
  refine X64.fn_of (l := [Math64.sinpi_above Calls64.asif_m64_sinpi_above]) AcospiNear.prog_eq
    AcospiNear.checks (List.forall_mem_singleton.mpr h) ?_
  machine_goal [u, left, c]
  obtain ⟨e, l⟩ := near_limit (acospi_near_eq u (lo left) c) (Math64.sinpi_above_mono ..) hp
  extract_lets x1 x2 x3 x4 x5 w6 w7
  have a : x4 = midArg c := midArg_x86 rfl
  rw [show x5 = bif lo left == 0#32 then x4 else 0x40000000000000#64 - x4 from rfl, a,
    show w6 = _ from (congrArg (· &&& 0x7ff#32) (BitVec.add_comm ..)).trans
      (midBits_10_x86 rfl)]
  exact ⟨e, (BitVec.add_comm ..).trans l.symm⟩

lift_program AsinpiNear (X64.cfg [Math64.regs Calls64.asif_m64_sinpi_above])
  Calls64.asif_m64_asinpi_near 200

theorem asinpi_near {E : Env} {Ab : State → Prop}
    (h : X64.Fn E Ab (Math64.sinpi_above Calls64.asif_m64_sinpi_above)) :
    X64.Fn E Ab (Math64.asinpi_near Calls64.asif_m64_asinpi_near) := by
  refine X64.fn_of (l := [Math64.sinpi_above Calls64.asif_m64_sinpi_above]) AsinpiNear.prog_eq
    AsinpiNear.checks (List.forall_mem_singleton.mpr h) ?_
  machine_goal [u, c]
  obtain ⟨e, l⟩ := near_limit (asinpi_near_eq u c) (Math64.sinpi_above_mono ..) hp
  extract_lets x1 x2 x3 x4 w5 x6 w7
  rw [show x4 = midArg c from midArg_x86 rfl,
    show w5 = _ from midBits_10_x86 rfl]
  exact ⟨e, l.symm⟩

end AsIf.X86.Machine64
