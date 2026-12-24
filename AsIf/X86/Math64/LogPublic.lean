import AsIf.Machine.Proof
import AsIf.X86.Calls64
import AsIf.Machine.Math64.Cbrt
import AsIf.Machine.Math64.LogWays

/-! `as_if_log_cr`, `as_if_log2_cr` and `as_if_log10_cr` in the image for x86-64 Linux. -/

namespace AsIf.X86.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64
open AsIf.Machine.Math64.PowerRound AsIf.Machine.Math64.LogWays

/-- The functions that all three call. -/
noncomputable abbrev LogWays.callees : Callees :=
  [Math64.log_special Calls64.asif_m64_log_special, Math64.normalize Calls64.asif_m64_normalize,
    Math64.ln Calls64.asif_m64_ln, Math64.log_exact Calls64.asif_m64_log_exact]

lift_program Log (X64.cfg [Math64.regs Calls64.asif_m64_log_special,
  Math64.regs Calls64.asif_m64_normalize, Math64.regs Calls64.asif_m64_ln,
  Math64.regs Calls64.asif_m64_log_exact]) Calls64.as_if_log_cr 200

theorem log {E : Env} {Ab : State → Prop} (h : ∀ d ∈ LogWays.callees, X64.Fn E Ab d) :
    X64.Fn E Ab (Math64.unary as_if_log_cr Calls64.as_if_log_cr) := by
  refine X64.fn_of Log.prog_eq Log.checks (l := LogWays.callees) h ?_
  machine_goal [x]
  obtain ⟨out, rest⟩ := ways_of (log_eq · x)
  rw [inside_x86]
  refine ⟨fun g => ?_, fun g => out ((Bool.not_eq_false' _).mp g)⟩
  · have g := (Bool.not_eq_true' _).mp g
    obtain ⟨u, m⟩ := inside g
    obtain ⟨one, t⟩ := rest g
    refine ⟨one, fun o => ⟨u, m, ?_⟩⟩
    exact tail_x86 (t o) hp (ln_num m) m (by unfold Mantissa; decide)

lift_program Log2 (X64.cfg [Math64.regs Calls64.asif_m64_log_special,
  Math64.regs Calls64.asif_m64_normalize, Math64.regs Calls64.asif_m64_ln,
  Math64.regs Calls64.asif_m64_log_exact]) Calls64.as_if_log2_cr 200

theorem log2 {E : Env} {Ab : State → Prop} (h : ∀ d ∈ LogWays.callees, X64.Fn E Ab d) :
    X64.Fn E Ab (Math64.unary as_if_log2_cr Calls64.as_if_log2_cr) := by
  refine X64.fn_of Log2.prog_eq Log2.checks (l := LogWays.callees) h ?_
  machine_goal [x]
  obtain ⟨out, rest⟩ := ways_of (log2_eq · x)
  rw [inside_x86]
  refine ⟨fun g => ?_, fun g => out ((Bool.not_eq_false' _).mp g)⟩
  · have g := (Bool.not_eq_true' _).mp g
    obtain ⟨u, m⟩ := inside g
    obtain ⟨one, t⟩ := rest g
    refine ⟨u, one, fun o => ⟨m, ?_⟩⟩
    simp only [dfma_comm 0x3ff71547652b82fe#64]
    exact tail_x86 (t o) hp (log2_num m) m (by unfold Mantissa; decide)

lift_program Log10 (X64.cfg [Math64.regs Calls64.asif_m64_log_special,
  Math64.regs Calls64.asif_m64_normalize, Math64.regs Calls64.asif_m64_ln,
  Math64.regs Calls64.asif_m64_log_exact]) Calls64.as_if_log10_cr 200

theorem log10 {E : Env} {Ab : State → Prop} (h : ∀ d ∈ LogWays.callees, X64.Fn E Ab d) :
    X64.Fn E Ab (Math64.unary as_if_log10_cr Calls64.as_if_log10_cr) := by
  refine X64.fn_of Log10.prog_eq Log10.checks (l := LogWays.callees) h ?_
  machine_goal [x]
  obtain ⟨out, rest⟩ := ways_of (log10_eq · x)
  rw [inside_x86]
  refine ⟨fun g => ?_, fun g => out ((Bool.not_eq_false' _).mp g)⟩
  · have g := (Bool.not_eq_true' _).mp g
    obtain ⟨u, m⟩ := inside g
    obtain ⟨one, t⟩ := rest g
    refine ⟨one, fun o => ⟨u, m, ?_⟩⟩
    simp only [dfma_comm 0x3fdbcb7b1526e50e#64]
    exact tail_x86 (t o) hp (log10_num m) m (by unfold Mantissa; decide)

end AsIf.X86.Machine64
