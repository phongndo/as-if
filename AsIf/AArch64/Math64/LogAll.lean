import AsIf.AArch64.Math64.Cbrt
import AsIf.AArch64.Math64.HyperSideAll
import AsIf.AArch64.Math64.LnSideAll
import AsIf.AArch64.Math64.Log
import AsIf.AArch64.Math64.Log1pPublic
import AsIf.AArch64.Math64.Log1p
import AsIf.AArch64.Math64.LogPublic
import AsIf.AArch64.Math64.Round

/-!
**The bytes of `as_if_log_cr`, `as_if_log2_cr`, `as_if_log10_cr` and `as_if_log1p_cr` in the image
for AArch64 macOS compute the Lean definitions**, for every argument for which the search of the
definition ends. No function of the image that they call is a hypothesis.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

variable {E : Env} {Ab : State → Prop}

/-- The functions that the first three call. -/
theorem LogWays.calls : ∀ d ∈ LogWays.callees, A64.Fn E Ab d :=
  have exact :=
    log_exact (List.forall_mem_cons.mpr ⟨nearest, List.forall_mem_singleton.mpr ln_search⟩)
  List.forall_mem_cons.mpr ⟨log_special, List.forall_mem_cons.mpr ⟨normalize.fn,
    List.forall_mem_cons.mpr ⟨ln, List.forall_mem_singleton.mpr exact⟩⟩⟩

theorem log_cr : A64.Fn E Ab (Math64.unary as_if_log_cr Calls64.as_if_log_cr) :=
  log LogWays.calls

theorem log2_cr : A64.Fn E Ab (Math64.unary as_if_log2_cr Calls64.as_if_log2_cr) :=
  log2 LogWays.calls

theorem log10_cr : A64.Fn E Ab (Math64.unary as_if_log10_cr Calls64.as_if_log10_cr) :=
  log10 LogWays.calls

theorem log1p_cr :
    A64.Fn E Ab (Math64.unary as_if_log1p_cr Calls64.as_if_log1p_cr) :=
  have dd := log1p_dd (List.forall_mem_cons.mpr ⟨normalize.fn, List.forall_mem_cons.mpr ⟨ln,
    List.forall_mem_singleton.mpr (log_dd ln)⟩⟩)
  have guess := log1p_guess (List.forall_mem_cons.mpr ⟨dd, List.forall_mem_singleton.mpr dd_near⟩)
  have near := log1p_near hyper_above_all
  log1p (List.forall_mem_cons.mpr ⟨guess, List.forall_mem_singleton.mpr near⟩)

end AsIf.AArch64.Machine64
