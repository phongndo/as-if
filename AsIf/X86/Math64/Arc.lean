import AsIf.Machine.Proof
import AsIf.X86.Calls64
import AsIf.Machine.Math64.Arc

/-! The functions behind the inverse hyperbolic functions in the image for x86-64 Linux. -/

namespace AsIf.X86.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64
open AsIf.Machine.Math64 AsIf.Machine.Math64.PowerRound

lift_program AcoshCore (X64.cfg [Math64.log_dd Calls64.asif_m64_log_dd])
  Calls64.asif_m64_acosh_core 200

theorem acosh_core {E : Env} {Ab : State → Prop}
    (h : X64.Fn E Ab (Math64.log_dd Calls64.asif_m64_log_dd)) :
    X64.Fn E Ab (Math64.acosh_core Calls64.asif_m64_acosh_core) := by
  refine X64.fn_of AcoshCore.prog_eq AcoshCore.checks (l := [Math64.log_dd Calls64.asif_m64_log_dd])
    (List.forall_mem_singleton.mpr h) ?_
  machine_goal [x]
  have := range_of_bits (Nat.succ_le_of_lt hp.1) (Nat.le_of_lt hp.2) (by decide)
  extract_lets
  refine ⟨by num64_range, ?_⟩
  simp +zetaDelta only [asif_m64_acosh_core, asif_m64_dd_mul_d, asif_m64_dd_add, asif_m64_dd_sqrt,
    asif_m64_two_sum, asif_m64_two_prod, one_sub]
  simp only [machine_float, and_self]

lift_program AsinhCore (X64.cfg [Math64.log_dd Calls64.asif_m64_log_dd])
  Calls64.asif_m64_asinh_core 200

theorem asinh_core {E : Env} {Ab : State → Prop}
    (h : X64.Fn E Ab (Math64.log_dd Calls64.asif_m64_log_dd)) :
    X64.Fn E Ab (Math64.asinh_core Calls64.asif_m64_asinh_core) := by
  refine X64.fn_of AsinhCore.prog_eq AsinhCore.checks (l := [Math64.log_dd Calls64.asif_m64_log_dd])
    (List.forall_mem_singleton.mpr h) ?_
  machine_goal [x]
  have := range_of_bits hp.1 (Nat.le_of_lt hp.2) (by decide)
  extract_lets
  refine ⟨by num64_range, ?_⟩
  simp +zetaDelta only [asif_m64_asinh_core, asif_m64_dd_add, asif_m64_dd_sqrt,
    asif_m64_two_sum, asif_m64_two_prod, one_sub]
  simp only [machine_float, and_self]

lift_program AtanhCore (X64.cfg [Math64.log_dd Calls64.asif_m64_log_dd])
  Calls64.asif_m64_atanh_core 200

theorem atanh_core {E : Env} {Ab : State → Prop}
    (h : X64.Fn E Ab (Math64.log_dd Calls64.asif_m64_log_dd)) :
    X64.Fn E Ab (Math64.atanh_core Calls64.asif_m64_atanh_core) := by
  refine X64.fn_of AtanhCore.prog_eq AtanhCore.checks (l := [Math64.log_dd Calls64.asif_m64_log_dd])
    (List.forall_mem_singleton.mpr h) ?_
  machine_goal [x]
  have := range_of_bits (Nat.zero_le _) (Nat.le_sub_one_of_lt hp) (by decide)
  extract_lets
  refine ⟨by num64_range, ?_⟩
  simp +zetaDelta only [asif_m64_atanh_core, asif_m64_dd_div, asif_m64_fast_two_sum]
  simp only [machine_float, and_self]

/-- The functions that `arc_near` calls. -/
noncomputable abbrev ArcNear.callees : Callees :=
  [Math64.normalize Calls64.asif_m64_normalize, Math64.hyper_above Calls64.asif_m64_hyper_above]

lift_program ArcNear (X64.cfg [Math64.regs Calls64.asif_m64_normalize,
  Math64.regs Calls64.asif_m64_hyper_above]) Calls64.asif_m64_arc_near 200

theorem arc_near {E : Env} {Ab : State → Prop} (h : ∀ d ∈ ArcNear.callees, X64.Fn E Ab d) :
    X64.Fn E Ab (Math64.arc_near Calls64.asif_m64_arc_near) := by
  refine X64.fn_of ArcNear.prog_eq ArcNear.checks (l := ArcNear.callees) h ?_
  machine_goal [i, u, c]
  have mid := midM_eq c
  dsimp only at mid ⊢
  rw [← mid, mid_args_11]
  obtain ⟨e, v⟩ := arc_near_way (mid_args c).1 rfl hp.2
  exact ⟨hp.1, e, (BitVec.add_comm ..).trans v⟩

end AsIf.X86.Machine64
