import AsIf.AArch64.Math64.LnSideAll
import AsIf.AArch64.Math64.PowPublic
import AsIf.AArch64.Math64.PowfPublic

/-!
**The bytes of `as_if_pow_cr` and `as_if_powf_cr` in the image for Apple silicon compute the Lean
definitions**, for all arguments for which the search of the definition ends. No function of the
image that they call is a hypothesis.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

theorem pow_cr {E : Env} {Ab : State → Prop} :
    A64.Fn E Ab (Math64.binary as_if_pow_cr Calls64.as_if_pow_cr) := pow ln_search

theorem powf_cr {E : Env} {Ab : State → Prop} :
    A64.Fn E Ab (Math64.powf Calls64.as_if_powf_cr) := powf ln_search

end AsIf.AArch64.Machine64
