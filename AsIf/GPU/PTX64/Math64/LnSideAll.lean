import AsIf.GPU.PTX64.Math64.Add
import AsIf.GPU.PTX64.Math64.Copy
import AsIf.GPU.PTX64.Math64.DivLimb
import AsIf.GPU.PTX64.Math64.Free
import AsIf.GPU.PTX64.Math64.Limbs
import AsIf.GPU.PTX64.Math64.LnSideAtanh
import AsIf.GPU.PTX64.Math64.LnSideSearch
import AsIf.GPU.PTX64.Math64.LnSideTry
import AsIf.GPU.PTX64.Math64.More
import AsIf.GPU.PTX64.Math64.Mul
import AsIf.GPU.PTX64.Math64.MulLimb
import AsIf.GPU.PTX64.Math64.Shr
import AsIf.GPU.PTX64.Math64.Sub

/-!
**The PTX text of `asif_m64_ln_side` and of the five functions under it keeps the contracts.** What
is left is `System W`: what `malloc` and `free` of the system do.
-/

namespace AsIf.GPU.PTX64.Machine64

theorem two_atanh {W : World} (h : HasMath64 W) (y : System W) :
    HFulfils W Lib.asif_m64_two_atanh HSpecs.asif_m64_two_atanh :=
  TwoAtanh.right h (limbs h y) div_limb mul_limb copy add mul (free h y)

theorem ln_ratio {W : World} (h : HasMath64 W) (y : System W) :
    HFulfils W Lib.asif_m64_ln_ratio HSpecs.asif_m64_ln_ratio :=
  LnRatio.right h (two_atanh h y)

theorem ln_mantissa {W : World} (h : HasMath64 W) (y : System W) :
    HFulfils W Lib.asif_m64_ln_mantissa HSpecs.asif_m64_ln_mantissa :=
  LnMantissa.right h (ln_ratio h y) (two_atanh h y)

theorem ln_term {W : World} (h : HasMath64 W) (y : System W) :
    HFulfils W Lib.asif_m64_ln_term HSpecs.asif_m64_ln_term :=
  LnTerm.right h (limbs h y) copy mul_limb shr add (free h y)

theorem ln_try {W : World} (h : HasMath64 W) (y : System W) :
    HFulfils W Lib.asif_m64_ln_try HSpecs.asif_m64_ln_try :=
  LnTry.right h (limbs h y) (ln_ratio h y) (ln_mantissa h y) (ln_term h y) sub (free h y)

/-- **The PTX text of `asif_m64_ln_side` is right**, for every argument for which the search of the
definition ends. -/
theorem ln_side {W : World} (h : HasMath64 W) (y : System W) :
    Fulfils W Lib.asif_m64_ln_side Specs.asif_m64_ln_side :=
  LnSearch.right h (ln_try h y) (more h)

end AsIf.GPU.PTX64.Machine64
