import AsIf.AArch64.Math64.Arc
import AsIf.AArch64.Math64.ArcPublic
import AsIf.AArch64.Math64.Cbrt
import AsIf.AArch64.Math64.HyperSideAll
import AsIf.AArch64.Math64.Log
import AsIf.AArch64.Math64.Log1p
import AsIf.AArch64.Math64.Round

/-!
**The bytes of `as_if_asinh_cr`, `as_if_atanh_cr` and `as_if_acosh_cr` in the image for
AArch64 macOS compute the Lean definitions**, for every argument for which the search of the
definition ends. No function of the image that they call is a hypothesis.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

variable {E : Env} {Ab : State → Prop}

theorem ArcNear.calls :
    A64.Fn E Ab (Math64.arc_near Calls64.asif_m64_arc_near) :=
  arc_near (List.forall_mem_cons.mpr ⟨normalize.fn, List.forall_mem_singleton.mpr hyper_above_all⟩)

theorem asinh_cr :
    A64.Fn E Ab (Math64.unary as_if_asinh_cr Calls64.as_if_asinh_cr) :=
  asinh (List.forall_mem_cons.mpr ⟨asinh_core (log_dd ln), List.forall_mem_cons.mpr ⟨normalize.fn,
    List.forall_mem_cons.mpr ⟨ln, List.forall_mem_cons.mpr ⟨dd_near,
    List.forall_mem_singleton.mpr ArcNear.calls⟩⟩⟩⟩)

theorem acosh_cr :
    A64.Fn E Ab (Math64.unary as_if_acosh_cr Calls64.as_if_acosh_cr) :=
  acosh (List.forall_mem_cons.mpr ⟨acosh_core (log_dd ln), List.forall_mem_cons.mpr ⟨normalize.fn,
    List.forall_mem_cons.mpr ⟨ln, List.forall_mem_cons.mpr ⟨dd_near,
    List.forall_mem_singleton.mpr ArcNear.calls⟩⟩⟩⟩)

theorem atanh_cr :
    A64.Fn E Ab (Math64.unary as_if_atanh_cr Calls64.as_if_atanh_cr) :=
  atanh (List.forall_mem_cons.mpr ⟨atanh_core (log_dd ln), List.forall_mem_cons.mpr ⟨dd_near,
    List.forall_mem_singleton.mpr ArcNear.calls⟩⟩)

end AsIf.AArch64.Machine64
