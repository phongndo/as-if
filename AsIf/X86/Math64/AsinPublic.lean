import AsIf.Machine.Math64.AsinWays
import AsIf.X86.Math64.Asin
import AsIf.X86.Math64.Round

/-! The machine code of the public arc sines and arc cosines on x86-64. -/

namespace AsIf.X86.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Range AsIf.Math64
open AsIf.Machine.Math64.Atan

lift_program AsinCr (X64.cfg [Math64.regs Calls64.asif_m64_atan_leg,
  Math64.regs Calls64.asif_m64_atan_core,
  Math64.regs Calls64.asif_m64_dd_near,
  Math64.regs Calls64.asif_m64_asin_near])
  Calls64.as_if_asin_cr 300

theorem asin {E : Env} {Ab : State → Prop} (P : Places)
    (above : X64.Fn E Ab (Math64.trig_above Calls64.asif_m64_trig_above)) :
    X64.Fn E Ab (Math64.unary as_if_asin_cr Calls64.as_if_asin_cr) := by
  refine X64.fn_of (l := [Math64.atan_leg Calls64.asif_m64_atan_leg,
    Math64.atan_core Calls64.asif_m64_atan_core,
    Math64.dd_near Calls64.asif_m64_dd_near,
    Math64.asin_near Calls64.asif_m64_asin_near])
    AsinCr.prog_eq AsinCr.checks (List.forall_mem_cons.mpr ⟨atan_leg,
      List.forall_mem_cons.mpr ⟨atan_core,
      List.forall_mem_cons.mpr ⟨dd_near,
      List.forall_mem_singleton.mpr (asin_near above)⟩⟩⟩) ?_
  machine_goal [x]
  exact asin_goal P rfl hp

lift_program AcosCr (X64.cfg [Math64.regs Calls64.asif_m64_atan_leg,
  Math64.regs Calls64.asif_m64_atan_core,
  Math64.regs Calls64.asif_m64_dd_near,
  Math64.regs Calls64.asif_m64_acos_near])
  Calls64.as_if_acos_cr 300

theorem acos {E : Env} {Ab : State → Prop} (P : Places)
    (above : X64.Fn E Ab (Math64.trig_above Calls64.asif_m64_trig_above)) :
    X64.Fn E Ab (Math64.unary as_if_acos_cr Calls64.as_if_acos_cr) := by
  refine X64.fn_of (l := [Math64.atan_leg Calls64.asif_m64_atan_leg,
    Math64.atan_core Calls64.asif_m64_atan_core,
    Math64.dd_near Calls64.asif_m64_dd_near,
    Math64.acos_near Calls64.asif_m64_acos_near])
    AcosCr.prog_eq AcosCr.checks (List.forall_mem_cons.mpr ⟨atan_leg,
      List.forall_mem_cons.mpr ⟨atan_core,
      List.forall_mem_cons.mpr ⟨dd_near,
      List.forall_mem_singleton.mpr (acos_near above)⟩⟩⟩) ?_
  machine_goal [x]
  rw [acos_limit, branch_cond (b := BitVec.slt x 0#64)]
  exact acos_goal P rfl rfl hp

lift_program AsinpiCr (X64.cfg [Math64.regs Calls64.asif_m64_atanpi_tiny,
  Math64.regs Calls64.asif_m64_atan_leg,
  Math64.regs Calls64.asif_m64_atan_core,
  Math64.regs Calls64.asif_m64_atan_half_turns,
  Math64.regs Calls64.asif_m64_dd_near,
  Math64.regs Calls64.asif_m64_asinpi_near])
  Calls64.as_if_asinpi_cr 300

theorem asinpi {E : Env} {Ab : State → Prop} (P : Places)
    (above : X64.Fn E Ab (Math64.sinpi_above Calls64.asif_m64_sinpi_above)) :
    X64.Fn E Ab (Math64.unary as_if_asinpi_cr Calls64.as_if_asinpi_cr) := by
  refine X64.fn_of (l := [Math64.atanpi_tiny Calls64.asif_m64_atanpi_tiny,
    Math64.atan_leg Calls64.asif_m64_atan_leg,
    Math64.atan_core Calls64.asif_m64_atan_core,
    Math64.atan_half_turns Calls64.asif_m64_atan_half_turns,
    Math64.dd_near Calls64.asif_m64_dd_near,
    Math64.asinpi_near Calls64.asif_m64_asinpi_near])
    AsinpiCr.prog_eq AsinpiCr.checks (List.forall_mem_cons.mpr ⟨atanpi_tiny dd_code,
      List.forall_mem_cons.mpr ⟨atan_leg,
      List.forall_mem_cons.mpr ⟨atan_core,
      List.forall_mem_cons.mpr ⟨atan_half_turns,
      List.forall_mem_cons.mpr ⟨dd_near,
      List.forall_mem_singleton.mpr (asinpi_near above)⟩⟩⟩⟩⟩) ?_
  machine_goal [x]
  simp only [sign_mask, sign_x86 x 0x3fe0000000000000#64 (by decide)]
  exact asinpi_goal P rfl hp

lift_program AcospiCr (X64.cfg [Math64.regs Calls64.asif_m64_atan_leg,
  Math64.regs Calls64.asif_m64_atan_core,
  Math64.regs Calls64.asif_m64_atan_half_turns,
  Math64.regs Calls64.asif_m64_dd_near,
  Math64.regs Calls64.asif_m64_acospi_near])
  Calls64.as_if_acospi_cr 300

theorem acospi {E : Env} {Ab : State → Prop} (P : Places)
    (above : X64.Fn E Ab (Math64.sinpi_above Calls64.asif_m64_sinpi_above)) :
    X64.Fn E Ab (Math64.unary as_if_acospi_cr Calls64.as_if_acospi_cr) := by
  refine X64.fn_of (l := [Math64.atan_leg Calls64.asif_m64_atan_leg,
    Math64.atan_core Calls64.asif_m64_atan_core,
    Math64.atan_half_turns Calls64.asif_m64_atan_half_turns,
    Math64.dd_near Calls64.asif_m64_dd_near,
    Math64.acospi_near Calls64.asif_m64_acospi_near])
    AcospiCr.prog_eq AcospiCr.checks (List.forall_mem_cons.mpr ⟨atan_leg,
      List.forall_mem_cons.mpr ⟨atan_core,
      List.forall_mem_cons.mpr ⟨atan_half_turns,
      List.forall_mem_cons.mpr ⟨dd_near,
      List.forall_mem_singleton.mpr (acospi_near above)⟩⟩⟩⟩) ?_
  machine_goal [x]
  rw [branch_cond (b := BitVec.slt x 0#64)]
  exact acospi_goal P rfl rfl hp

end AsIf.X86.Machine64
