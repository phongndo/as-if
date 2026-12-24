import AsIf.AArch64.Math64.Exp
import AsIf.AArch64.Math64.Hyper
import AsIf.AArch64.Math64.HyperPublic
import AsIf.AArch64.Math64.Round

/-!
**The bytes of `as_if_expm1_cr`, `as_if_cosh_cr`, `as_if_sinh_cr` and `as_if_tanh_cr` in the image
for AArch64 macOS compute the Lean definitions**, for every argument for which the search of the
definition ends. Two facts are hypotheses: `above`, the code of the search `asif_m64_hyper_above`,
and for `cosh`, `sinh` and `tanh` the error bounds `Places`, which
`real/AsIfReal/Machine/Places.lean` proves.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

namespace HyperAll

variable {E : Env} {Ab : State → Prop}

theorem parts : A64.Fn E Ab (Math64.exp_parts Calls64.asif_m64_exp_parts) :=
  exp_parts (List.forall_mem_singleton.mpr exp_core)

theorem far : A64.Fn E Ab (Math64.exp_far Calls64.asif_m64_exp_far) :=
  exp_far (List.forall_mem_cons.mpr ⟨parts, List.forall_mem_singleton.mpr dd_code⟩)

theorem core : A64.Fn E Ab (Math64.expm1_core Calls64.asif_m64_expm1_core) :=
  expm1_core (List.forall_mem_cons.mpr ⟨expm1_ratio, List.forall_mem_singleton.mpr parts⟩)

end HyperAll

open HyperAll

theorem expm1_cr {E : Env} {Ab : State → Prop}
    (above : A64.Fn E Ab (Math64.hyper_above Calls64.asif_m64_hyper_above)) :
    A64.Fn E Ab (Math64.unary as_if_expm1_cr Calls64.as_if_expm1_cr) :=
  expm1 (List.forall_mem_cons.mpr ⟨expm1_guess (List.forall_mem_cons.mpr ⟨core,
    List.forall_mem_cons.mpr ⟨dd_near, List.forall_mem_singleton.mpr far⟩⟩),
    List.forall_mem_singleton.mpr (hyper_near above)⟩)

theorem cosh_cr {E : Env} {Ab : State → Prop} (pl : Places)
    (above : A64.Fn E Ab (Math64.hyper_above Calls64.asif_m64_hyper_above)) :
    A64.Fn E Ab (Math64.unary as_if_cosh_cr Calls64.as_if_cosh_cr) :=
  cosh pl (List.forall_mem_cons.mpr
    ⟨cosh_dd (List.forall_mem_singleton.mpr (exp_dd (List.forall_mem_singleton.mpr parts))),
    List.forall_mem_cons.mpr ⟨dd_near, List.forall_mem_cons.mpr ⟨far,
    List.forall_mem_singleton.mpr (hyper_near above)⟩⟩⟩)

theorem sinh_cr {E : Env} {Ab : State → Prop} (pl : Places)
    (above : A64.Fn E Ab (Math64.hyper_above Calls64.asif_m64_hyper_above)) :
    A64.Fn E Ab (Math64.unary as_if_sinh_cr Calls64.as_if_sinh_cr) :=
  sinh pl (List.forall_mem_cons.mpr
    ⟨sinh_dd (List.forall_mem_singleton.mpr core),
    List.forall_mem_cons.mpr ⟨dd_near, List.forall_mem_cons.mpr ⟨far,
    List.forall_mem_singleton.mpr (hyper_near above)⟩⟩⟩)

theorem tanh_cr {E : Env} {Ab : State → Prop} (pl : Places)
    (above : A64.Fn E Ab (Math64.hyper_above Calls64.asif_m64_hyper_above)) :
    A64.Fn E Ab (Math64.unary as_if_tanh_cr Calls64.as_if_tanh_cr) :=
  tanh pl (List.forall_mem_cons.mpr
    ⟨tanh_dd (List.forall_mem_singleton.mpr core),
    List.forall_mem_cons.mpr ⟨dd_near, List.forall_mem_singleton.mpr (hyper_near above)⟩⟩)

end AsIf.AArch64.Machine64
