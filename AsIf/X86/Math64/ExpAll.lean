import AsIf.X86.Math64.Exp
import AsIf.X86.Math64.ExpPublic
import AsIf.X86.Math64.LnSideAll
import AsIf.X86.Math64.PowerRound
import AsIf.X86.Math64.Round

/-!
**The bytes of `as_if_exp_cr`, `as_if_exp2_cr` and `as_if_exp10_cr` in the image for x86-64 Linux
compute the Lean definitions**, for every argument for which the search of the definition ends.
No function of the image that they call is a hypothesis.
-/

namespace AsIf.X86.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

/-- The functions that all three call, from the bytes of `ln_side` alone. -/
theorem ExpWays.calls {E : Env} {Ab : State → Prop}
    (h : X64.Fn E Ab (Math64.ln_side Calls64.asif_m64_ln_side)) :
    ∀ d ∈ ExpWays.callees, X64.Fn E Ab d :=
  have hard := power_hard (List.forall_mem_cons.mpr ⟨nearest, List.forall_mem_singleton.mpr
    (power_near h)⟩)
  List.forall_mem_cons.mpr ⟨exp_core, List.forall_mem_singleton.mpr
    (power_round (List.forall_mem_singleton.mpr hard))⟩

theorem exp_cr {E : Env} {Ab : State → Prop} :
    X64.Fn E Ab (Math64.unary as_if_exp_cr Calls64.as_if_exp_cr) :=
  exp (ExpWays.calls ln_search)

theorem exp2_cr {E : Env} {Ab : State → Prop} :
    X64.Fn E Ab (Math64.unary as_if_exp2_cr Calls64.as_if_exp2_cr) :=
  exp2 (ExpWays.calls ln_search)

theorem exp10_cr {E : Env} {Ab : State → Prop} :
    X64.Fn E Ab (Math64.unary as_if_exp10_cr Calls64.as_if_exp10_cr) :=
  exp10 (ExpWays.calls ln_search)

end AsIf.X86.Machine64
