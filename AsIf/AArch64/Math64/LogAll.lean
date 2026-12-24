import AsIf.AArch64.Math64.Cbrt
import AsIf.AArch64.Math64.Log
import AsIf.AArch64.Math64.Log1pPublic
import AsIf.AArch64.Math64.Log1p
import AsIf.AArch64.Math64.LogPublic
import AsIf.AArch64.Math64.Round

/-!
**The bytes of `as_if_log_cr`, `as_if_log2_cr`, `as_if_log10_cr` and `as_if_log1p_cr` in the image
for AArch64 macOS compute the Lean definitions**, for every argument for which the search of the
definition ends. One fact is a hypothesis: `side`, the code of the search `asif_m64_ln_side`, for
the first three, and `above`, the code of the search `asif_m64_hyper_above`, for `log1p`.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

variable {E : Env} {Ab : State → Prop}

/-- The functions that the first three call, from the bytes of `ln_side` alone. -/
theorem LogWays.calls (side : A64.Fn E Ab (Math64.ln_side Calls64.asif_m64_ln_side)) :
    ∀ d ∈ LogWays.callees, A64.Fn E Ab d :=
  have exact := log_exact (List.forall_mem_cons.mpr ⟨nearest, List.forall_mem_singleton.mpr side⟩)
  List.forall_mem_cons.mpr ⟨log_special, List.forall_mem_cons.mpr ⟨normalize.fn,
    List.forall_mem_cons.mpr ⟨ln, List.forall_mem_singleton.mpr exact⟩⟩⟩

theorem log_cr (side : A64.Fn E Ab (Math64.ln_side Calls64.asif_m64_ln_side)) :
    A64.Fn E Ab (Math64.unary as_if_log_cr Calls64.as_if_log_cr) := log (LogWays.calls side)

theorem log2_cr (side : A64.Fn E Ab (Math64.ln_side Calls64.asif_m64_ln_side)) :
    A64.Fn E Ab (Math64.unary as_if_log2_cr Calls64.as_if_log2_cr) := log2 (LogWays.calls side)

theorem log10_cr (side : A64.Fn E Ab (Math64.ln_side Calls64.asif_m64_ln_side)) :
    A64.Fn E Ab (Math64.unary as_if_log10_cr Calls64.as_if_log10_cr) := log10 (LogWays.calls side)

theorem log1p_cr (above : A64.Fn E Ab (Math64.hyper_above Calls64.asif_m64_hyper_above)) :
    A64.Fn E Ab (Math64.unary as_if_log1p_cr Calls64.as_if_log1p_cr) :=
  have dd := log1p_dd (List.forall_mem_cons.mpr ⟨normalize.fn, List.forall_mem_cons.mpr ⟨ln,
    List.forall_mem_singleton.mpr (log_dd ln)⟩⟩)
  log1p (List.forall_mem_cons.mpr ⟨log1p_guess (List.forall_mem_cons.mpr ⟨dd,
    List.forall_mem_singleton.mpr dd_near⟩), List.forall_mem_singleton.mpr (log1p_near above)⟩)

end AsIf.AArch64.Machine64
