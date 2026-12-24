import AsIf.GPU.PTX64.Math64.LnSideAll
import AsIf.GPU.PTX64.Math64.PowPublic
import AsIf.GPU.PTX64.Math64.PowTie
import AsIf.GPU.PTX64.Math64.PowfPublic

/-!
`pow` and `powf` in the PTX text with all functions that they call. What is left is `System W`: what
`malloc` and `free` of the system do.
-/

namespace AsIf.GPU.PTX64.Machine64

theorem pow_cr {W : World} (h : HasMath64 W) (y : System W) :
    Fulfils W Lib.as_if_pow_cr Specs.as_if_pow_cr := pow h (pow_tie h y) (ln_side h y)

theorem powf_cr {W : World} (h : HasMath64 W) (y : System W) :
    Fulfils W Lib.as_if_powf_cr Specs.as_if_powf_cr := powf h (powf_tie h y) (ln_side h y)

end AsIf.GPU.PTX64.Machine64
