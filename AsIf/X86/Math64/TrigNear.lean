import AsIf.Machine.Math64.TrigNear
import AsIf.Machine.Proof
import AsIf.X86.Calls64

/-!
The four functions with a search in the image for x86-64 Linux. The search itself is a hypothesis
here, with its contract in `AsIf/Machine/Math64/Shared.lean`.
-/

namespace AsIf.X86.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

lift_program Trig.TrigNear (X64.cfg [Math64.regs Calls64.asif_m64_trig_above])
  Calls64.asif_m64_trig_near 300

theorem trig_near {E : Env} {Ab : State → Prop}
    (above : X64.Fn E Ab (Math64.trig_above Calls64.asif_m64_trig_above)) :
    X64.Fn E Ab (Math64.trig_near Calls64.asif_m64_trig_near) := by
  refine X64.fn_of Trig.TrigNear.prog_eq Trig.TrigNear.checks
    (l := [Math64.trig_above Calls64.asif_m64_trig_above])
    (fun d m => by cases List.mem_singleton.1 m; exact above) ?_
  machine_goal [s, u, c]
  obtain ⟨e, l⟩ := Math64.Trig.trig_near_limit hp
  rw [l]
  simp only [Math64.Trig.mid_sig, Math64.Trig.mid_exp] at e ⊢
  simp only [Math64.Atan.atanMid_x86, Math64.Atan.mid_10_x86,
    Math64.Trig.significand, Math64.Trig.expUp_eq, Math64.Trig.expDown_eq]
  exact ⟨e, BitVec.add_comm ..⟩

lift_program Trig.SinpiNear (X64.cfg [Math64.regs Calls64.asif_m64_sinpi_above])
  Calls64.asif_m64_sinpi_near 300

theorem sinpi_near {E : Env} {Ab : State → Prop}
    (above : X64.Fn E Ab (Math64.sinpi_above Calls64.asif_m64_sinpi_above)) :
    X64.Fn E Ab (Math64.sinpi_near Calls64.asif_m64_sinpi_near) := by
  refine X64.fn_of Trig.SinpiNear.prog_eq Trig.SinpiNear.checks
    (l := [Math64.sinpi_above Calls64.asif_m64_sinpi_above])
    (fun d m => by cases List.mem_singleton.1 m; exact above) ?_
  machine_goal [s, g, c]
  obtain ⟨e, l⟩ := Math64.Trig.sinpi_near_limit hp
  rw [l]
  simp only [Math64.Trig.mid_sig, Math64.Trig.mid_exp] at e ⊢
  simp only [BitVec.add_comm (bif _ then 0x429#32 else _)]
  simp only [Math64.Atan.atanMid_x86, Math64.Atan.mid_10_x86,
    Math64.Trig.anyM_eq, Math64.Trig.anyE_eq]
  exact ⟨e, BitVec.add_comm ..⟩

lift_program Trig.TanNear (X64.cfg [Math64.regs Calls64.asif_m64_tan_above])
  Calls64.asif_m64_tan_near 300

theorem tan_near {E : Env} {Ab : State → Prop}
    (above : X64.Fn E Ab (Math64.tan_above Calls64.asif_m64_tan_above)) :
    X64.Fn E Ab (Math64.tan_near Calls64.asif_m64_tan_near) := by
  refine X64.fn_of Trig.TanNear.prog_eq Trig.TanNear.checks
    (l := [Math64.tan_above Calls64.asif_m64_tan_above])
    (fun d m => by cases List.mem_singleton.1 m; exact above) ?_
  machine_goal [u, c]
  obtain ⟨e, l⟩ := Math64.Trig.tan_near_limit hp
  rw [l]
  simp only [Math64.Trig.mid_sig, Math64.Trig.mid_exp] at e ⊢
  simp only [Math64.Atan.atanMid_x86, Math64.Trig.mid_0,
    Math64.Trig.significand, Math64.Trig.expUp_eq, Math64.Trig.expDown_eq]
  exact ⟨e, BitVec.add_comm ..⟩

lift_program Trig.TanpiNear (X64.cfg [Math64.regs Calls64.asif_m64_tanpi_above])
  Calls64.asif_m64_tanpi_near 300

theorem tanpi_near {E : Env} {Ab : State → Prop}
    (above : X64.Fn E Ab (Math64.tanpi_above Calls64.asif_m64_tanpi_above)) :
    X64.Fn E Ab (Math64.tanpi_near Calls64.asif_m64_tanpi_near) := by
  refine X64.fn_of Trig.TanpiNear.prog_eq Trig.TanpiNear.checks
    (l := [Math64.tanpi_above Calls64.asif_m64_tanpi_above])
    (fun d m => by cases List.mem_singleton.1 m; exact above) ?_
  machine_goal [g, c]
  obtain ⟨e, l⟩ := Math64.Trig.tanpi_near_limit hp
  rw [l]
  simp only [Math64.Trig.mid_sig, Math64.Trig.mid_exp] at e ⊢
  simp only [Math64.Atan.atanMid_x86, Math64.Trig.mid_0,
    Math64.Trig.anyM_eq, Math64.Trig.anyE_mask]
  exact ⟨e, BitVec.add_comm ..⟩

end AsIf.X86.Machine64
