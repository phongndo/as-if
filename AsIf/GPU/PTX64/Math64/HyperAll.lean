import AsIf.GPU.PTX64.Math64.Add
import AsIf.GPU.PTX64.Math64.ExpLimbs
import AsIf.GPU.PTX64.Math64.Free
import AsIf.GPU.PTX64.Math64.HyperAbove
import AsIf.GPU.PTX64.Math64.HyperPublic
import AsIf.GPU.PTX64.Math64.Limbs
import AsIf.GPU.PTX64.Math64.LnTwo
import AsIf.GPU.PTX64.Math64.More
import AsIf.GPU.PTX64.Math64.Mul
import AsIf.GPU.PTX64.Math64.MulLimb
import AsIf.GPU.PTX64.Math64.Order
import AsIf.GPU.PTX64.Math64.Part
import AsIf.GPU.PTX64.Math64.Shr
import AsIf.GPU.PTX64.Math64.Whole

/-!
The PTX text of `asif_m64_hyper_side` and `asif_m64_hyper_above` with everything that they call, and
with them `expm1`, `cosh`, `sinh` and `tanh`. `System W` says that `malloc` and `free` keep their
contracts. `Places` has the facts about the Lean sources that need the error bounds of `real/`, here
that the results of `cosh_dd`, `sinh_dd` and `tanh_dd` are finite. It is proved there as
`AsIfReal.Machine.places`.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine

variable {W : World}

theorem hyper_side (h : HasMath64 W) (y : System W) :
    HFulfils W Lib.asif_m64_hyper_side HSpecs.asif_m64_hyper_side :=
  HyperSide.right h (limbs h y) (free h y) whole shr mul_limb (ln_split h y) (exp_limbs h y) mul
    part add (order h y)

theorem hyper_above (h : HasMath64 W) (y : System W) :
    Fulfils W Lib.asif_m64_hyper_above Specs.asif_m64_hyper_above :=
  HyperAbove.right h (hyper_side h y) (more h)

theorem expm1_cr (h : HasMath64 W) (y : System W) :
    Fulfils W Lib.as_if_expm1_cr Specs.as_if_expm1_cr := expm1 h (hyper_above h y)

theorem cosh_cr (pl : Places) (h : HasMath64 W) (y : System W) :
    Fulfils W Lib.as_if_cosh_cr Specs.as_if_cosh_cr := cosh h pl (hyper_above h y)

theorem sinh_cr (pl : Places) (h : HasMath64 W) (y : System W) :
    Fulfils W Lib.as_if_sinh_cr Specs.as_if_sinh_cr := sinh h pl (hyper_above h y)

theorem tanh_cr (pl : Places) (h : HasMath64 W) (y : System W) :
    Fulfils W Lib.as_if_tanh_cr Specs.as_if_tanh_cr := tanh h pl (hyper_above h y)

end AsIf.GPU.PTX64.Machine64
