import AsIf.Machine.Proof
import AsIf.AArch64.Calls64
import AsIf.Machine.Math64.Log1p

/-! `asif_m64_log_dd` and the functions of `as_if_log1p_cr` in the image for AArch64 macOS. -/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64
open AsIf.Machine.Math64 AsIf.Machine.Math64.PowerRound

lift_program LogDd (A64.cfg [Math64.ln Calls64.asif_m64_ln]) Calls64.asif_m64_log_dd 100

theorem log_dd {E : Env} {Ab : State → Prop} (h : A64.Fn E Ab (Math64.ln Calls64.asif_m64_ln)) :
    A64.Fn E Ab (Math64.log_dd Calls64.asif_m64_log_dd) := by
  refine A64.fn_of LogDd.prog_eq LogDd.checks (l := [Math64.ln Calls64.asif_m64_ln])
    (List.forall_mem_singleton.mpr h) ?_
  machine_goal [a, b]
  have form := log_dd_form a b
  dsimp only at form ⊢
  rw [form]
  exact ⟨fraction_range a, rfl, rfl⟩

/-- The functions that `log1p_dd` calls. -/
abbrev Log1pDd.callees : Callees := [Math64.normalize Calls64.asif_m64_normalize,
  Math64.ln Calls64.asif_m64_ln, Math64.log_dd Calls64.asif_m64_log_dd]

lift_program Log1pDd (A64.cfg Log1pDd.callees) Calls64.asif_m64_log1p_dd 200

theorem log1p_dd {E : Env} {Ab : State → Prop} (h : ∀ d ∈ Log1pDd.callees, A64.Fn E Ab d) :
    A64.Fn E Ab (Math64.log1p_dd Calls64.asif_m64_log1p_dd) := by
  refine A64.fn_of Log1pDd.prog_eq Log1pDd.checks h ?_
  machine_goal [x]
  have large : AboveMinusOne x := hp
  rw [at_least]
  refine ⟨fun s => ?_, fun s => ⟨fun l => ?_, fun l => ?_⟩⟩
  · have form := log1p_small s
    dsimp only at form ⊢
    rw [form]
    simp only [machine_float, and_self]
  · rw [log1p_large s l]
    exact ⟨(large.large l).1, (large.large l).2, rfl, rfl⟩
  · rw [log1p_middle s l]
    exact ⟨large.sum, rfl, rfl⟩

end AsIf.AArch64.Machine64
