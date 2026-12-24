import AsIf.Machine.Proof
import AsIf.X86.Calls64
import AsIf.Machine.Math64.ExpWays

/-! `as_if_exp_cr`, `as_if_exp2_cr` and `as_if_exp10_cr` in the image for x86-64 Linux. -/

namespace AsIf.X86.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Range AsIf.Math64
open AsIf.Machine.Math64.PowerRound AsIf.Machine.Math64.ExpWays

/-- The functions that all three call. -/
noncomputable abbrev ExpWays.callees : Callees :=
  [Math64.exp_core Calls64.asif_m64_exp_core, Math64.power_round Calls64.asif_m64_power_round]

lift_program Exp (X64.cfg [Math64.regs Calls64.asif_m64_exp_core,
  Math64.regs Calls64.asif_m64_power_round]) Calls64.as_if_exp_cr 300

theorem exp {E : Env} {Ab : State → Prop} (h : ∀ d ∈ ExpWays.callees, X64.Fn E Ab d) :
    X64.Fn E Ab (Math64.unary as_if_exp_cr Calls64.as_if_exp_cr) := by
  refine X64.fn_of Exp.prog_eq Exp.checks (l := ExpWays.callees) h ?_
  machine_goal [x]
  simp only [not_above]
  refine ⟨fun h => ?_, fun h => ⟨fun g => ?_, fun g => ?_⟩⟩
  · exact outside_x86 (exp_out (by rw [(Bool.not_eq_true' _).mp h]; rfl))
  · exact exp_slow (by base_ok) hp (by rw [(Bool.not_eq_false' _).mp h, g]; rfl) fun t => by
      rw [t.i32.1, Sym.lo_up]
  · exact outside_x86 (exp_out (by rw [g, Bool.and_false]))

lift_program Exp2 (X64.cfg [Math64.regs Calls64.asif_m64_exp_core,
  Math64.regs Calls64.asif_m64_power_round]) Calls64.as_if_exp2_cr 300

theorem exp2 {E : Env} {Ab : State → Prop} (h : ∀ d ∈ ExpWays.callees, X64.Fn E Ab d) :
    X64.Fn E Ab (Math64.unary as_if_exp2_cr Calls64.as_if_exp2_cr) := by
  refine X64.fn_of Exp2.prog_eq Exp2.checks (l := ExpWays.callees) h ?_
  machine_goal [x]
  simp only [not_above]
  refine ⟨fun h => ?_, fun h => ⟨fun g => ?_, fun g => ?_⟩⟩
  · exact outside_x86 (exp2_out (by rw [(Bool.not_eq_true' _).mp h]; rfl))
  · exact outside_x86 (exp2_out (by rw [(Bool.not_eq_true' _).mp g, Bool.and_false]))
  · exact exp2_slow (by base_ok) hp
      (by rw [(Bool.not_eq_false' _).mp h, (Bool.not_eq_false' _).mp g]; rfl)
      fun t => by rw [t.i32.1, Sym.lo_up]

lift_program Exp10 (X64.cfg [Math64.regs Calls64.asif_m64_exp_core,
  Math64.regs Calls64.asif_m64_power_round]) Calls64.as_if_exp10_cr 300

theorem exp10 {E : Env} {Ab : State → Prop} (h : ∀ d ∈ ExpWays.callees, X64.Fn E Ab d) :
    X64.Fn E Ab (Math64.unary as_if_exp10_cr Calls64.as_if_exp10_cr) := by
  refine X64.fn_of Exp10.prog_eq Exp10.checks (l := ExpWays.callees) h ?_
  machine_goal [x]
  simp only [not_above]
  refine ⟨fun h => ⟨fun g => ?_, fun g => ?_⟩, fun h => ?_⟩
  · exact outside_x86 (exp10_out (by rw [(Bool.not_eq_true' _).mp g, Bool.and_false]))
  · have c : (dle x 0x40734413509f79fe#64 && dlt 0xc074400000000000#64 x) = true := by
      rw [h, (Bool.not_eq_false' _).mp g]; rfl
    have n : isNaN64 x = false := (dle_key.mp h).1
    have m : isNaN64 0x4037000000000000#64 = false := by decide +kernel
    rw [not_equal n m]
    refine ⟨fun d => ?_, fun d => ?_⟩
    · exact exp10_slow (by base_ok) hp c ((Bool.not_eq_true' _).mp d) fun t => by
        rw [t.i32.1, Sym.lo_up]
    · refine ⟨fun e => ?_, fun _ => exp10_at c ((Bool.not_eq_false' _).mp d)⟩
      rw [n, m] at e
      cases e
  · exact outside_x86 (exp10_out (by rw [h]; rfl))

end AsIf.X86.Machine64
