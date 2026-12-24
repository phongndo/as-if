import AsIf.GPU.PTX64.Math64.ExpPublic
import AsIf.GPU.PTX64.Math64.LnSideAll

/-!
**The PTX text of `as_if_exp_cr`, `as_if_exp2_cr` and `as_if_exp10_cr` computes the Lean
definitions**, for every argument for which the search of the definition ends. What is left is
`System W`: what `malloc` and `free` of the system do.
-/

namespace AsIf.GPU.PTX64.Machine64

theorem exp_cr {W : World} (h : HasMath64 W) (y : System W) :
    Fulfils W Lib.as_if_exp_cr Specs.as_if_exp_cr := exp h (ln_side h y)

theorem exp2_cr {W : World} (h : HasMath64 W) (y : System W) :
    Fulfils W Lib.as_if_exp2_cr Specs.as_if_exp2_cr := exp2 h (ln_side h y)

theorem exp10_cr {W : World} (h : HasMath64 W) (y : System W) :
    Fulfils W Lib.as_if_exp10_cr Specs.as_if_exp10_cr := exp10 h (ln_side h y)

end AsIf.GPU.PTX64.Machine64
