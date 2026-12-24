import AsIf.GPU.PTX64.Math64.Add
import AsIf.GPU.PTX64.Math64.Atan2
import AsIf.GPU.PTX64.Math64.Atan2fPublic
import AsIf.GPU.PTX64.Math64.AtanAbove
import AsIf.GPU.PTX64.Math64.AtanPublic
import AsIf.GPU.PTX64.Math64.CosRest
import AsIf.GPU.PTX64.Math64.Free
import AsIf.GPU.PTX64.Math64.Limbs
import AsIf.GPU.PTX64.Math64.More
import AsIf.GPU.PTX64.Math64.MulLimb
import AsIf.GPU.PTX64.Math64.Order
import AsIf.GPU.PTX64.Math64.Pi
import AsIf.GPU.PTX64.Math64.Shr
import AsIf.GPU.PTX64.Math64.SinRest
import AsIf.GPU.PTX64.Math64.Whole

/-!
The PTX text of the searches `asif_m64_atan2_above` and `asif_m64_atanpi_above` with everything that
they call, and with them `atan`, `atanpi`, `atan2` and `atan2f`. `System W` says that `malloc` and
`free` keep their contracts. `Places` has the facts about the Lean sources that need the error
bounds of `real/`, here bounds of the quotients in `atan_core`. It is proved there as
`AsIfReal.Machine.places`.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine

variable {W : World}

theorem atan2_side (h : HasMath64 W) (y : System W) :
    HFulfils W Lib.asif_m64_atan2_side HSpecs.asif_m64_atan2_side :=
  Atan2Side.right h (limbs h y) whole shr (sin_rest h (limbs h y) (free h y))
    (cos_rest h (limbs h y) (free h y)) mul_limb add (order h y) (free h y)

theorem atanpi_side (h : HasMath64 W) (y : System W) :
    HFulfils W Lib.asif_m64_atanpi_side HSpecs.asif_m64_atanpi_side :=
  AtanpiSide.right h (limbs h y) (pi h (limbs h y) (free h y)) whole shr
    (sin_rest h (limbs h y) (free h y)) (cos_rest h (limbs h y) (free h y)) mul_limb add
    (order h y) (free h y)

theorem atan2_above (h : HasMath64 W) (y : System W) :
    Fulfils W Lib.asif_m64_atan2_above Specs.asif_m64_atan2_above :=
  Atan2Above.right h (atan2_side h y) (more h)

theorem atanpi_above (h : HasMath64 W) (y : System W) :
    Fulfils W Lib.asif_m64_atanpi_above Specs.asif_m64_atanpi_above :=
  AtanpiAbove.right h (atanpi_side h y) (more h)

theorem atan_cr (pl : Places) (h : HasMath64 W) (y : System W) :
    Fulfils W Lib.as_if_atan_cr Specs.as_if_atan_cr := atan h pl (atan2_above h y)

theorem atanpi_cr (pl : Places) (h : HasMath64 W) (y : System W) :
    Fulfils W Lib.as_if_atanpi_cr Specs.as_if_atanpi_cr := atanpi h pl (atanpi_above h y)

theorem atan2_cr (pl : Places) (h : HasMath64 W) (y : System W) :
    Fulfils W Lib.as_if_atan2_cr Specs.as_if_atan2_cr := atan2 h pl (atan2_above h y)

theorem atan2f_cr (pl : Places) (h : HasMath64 W) (y : System W) :
    Fulfils W Lib.as_if_atan2f_cr Specs.as_if_atan2f_cr := atan2f h pl (atan2_above h y)

end AsIf.GPU.PTX64.Machine64
