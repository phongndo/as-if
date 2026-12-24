import AsIf.Machine.Proof
import AsIf.AArch64.Calls64
import AsIf.Machine.Math64.ExpWays

/-! `as_if_exp_cr`, `as_if_exp2_cr` and `as_if_exp10_cr` in the image for AArch64 macOS. -/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Range AsIf.Math64
open AsIf.Machine.Math64.PowerRound AsIf.Machine.Math64.ExpWays

/-- The functions that all three call. -/
noncomputable abbrev ExpWays.callees : Callees :=
  [Math64.exp_core Calls64.asif_m64_exp_core, Math64.power_round Calls64.asif_m64_power_round]

lift_program Exp (A64.cfg [Math64.regs Calls64.asif_m64_exp_core,
  Math64.regs Calls64.asif_m64_power_round]) Calls64.as_if_exp_cr 300

theorem exp {E : Env} {Ab : State → Prop} (h : ∀ d ∈ ExpWays.callees, A64.Fn E Ab d) :
    A64.Fn E Ab (Math64.unary as_if_exp_cr Calls64.as_if_exp_cr) := by
  refine A64.fn_of Exp.prog_eq Exp.checks (l := ExpWays.callees) h ?_
  machine_goal [x]
  simp only [greater, not_less]
  refine ⟨fun h => ⟨fun g => ?_, fun g => ?_⟩, fun h => ?_⟩
  · exact outside_arm (exp_out (by rw [(Bool.not_eq_true' _).mp g, Bool.and_false]))
  · exact exp_slow (by base_ok) hp (by rw [h, (Bool.not_eq_false' _).mp g]; rfl) fun t => by
      rw [t.i32.2, Sym.lo_up]
  · exact outside_arm (exp_out (by rw [h]; rfl))

lift_program Exp2 (A64.cfg [Math64.regs Calls64.asif_m64_exp_core,
  Math64.regs Calls64.asif_m64_power_round]) Calls64.as_if_exp2_cr 300

theorem exp2 {E : Env} {Ab : State → Prop} (h : ∀ d ∈ ExpWays.callees, A64.Fn E Ab d) :
    A64.Fn E Ab (Math64.unary as_if_exp2_cr Calls64.as_if_exp2_cr) := by
  refine A64.fn_of Exp2.prog_eq Exp2.checks (l := ExpWays.callees) h ?_
  machine_goal [x]
  simp only [greater]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact exp2_slow (by base_ok) hp h fun t => by rw [t.i32.2, Sym.lo_up]
  · exact outside_arm (exp2_out h)

lift_program Exp10 (A64.cfg [Math64.regs Calls64.asif_m64_exp_core,
  Math64.regs Calls64.asif_m64_power_round]) Calls64.as_if_exp10_cr 300

theorem exp10 {E : Env} {Ab : State → Prop} (h : ∀ d ∈ ExpWays.callees, A64.Fn E Ab d) :
    A64.Fn E Ab (Math64.unary as_if_exp10_cr Calls64.as_if_exp10_cr) := by
  refine A64.fn_of Exp10.prog_eq Exp10.checks (l := ExpWays.callees) h ?_
  machine_goal [x]
  simp only [greater_and, greater, not_less, Bool.not_not]
  refine ⟨fun h => ⟨fun d => ?_, fun d => ?_⟩, fun h => ?_⟩
  · exact exp10_at h d
  · exact exp10_slow (by base_ok) hp h d fun t => by rw [t.i32.2, Sym.lo_up]
  · exact outside_arm (exp10_out h)

end AsIf.AArch64.Machine64
