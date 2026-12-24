import AsIf.GPU.PTX64.Math64.AngleSide
import AsIf.GPU.PTX64.Math64.Free
import AsIf.GPU.PTX64.Math64.Limbs
import AsIf.GPU.PTX64.Math64.More
import AsIf.GPU.PTX64.Math64.Order
import AsIf.GPU.PTX64.Math64.Quarter
import AsIf.GPU.PTX64.Math64.TanAbove
import AsIf.GPU.PTX64.Math64.TanPublic
import AsIf.GPU.PTX64.Math64.TanSide
import AsIf.GPU.PTX64.Math64.TrigAbove
import AsIf.GPU.PTX64.Math64.TrigPiPublic
import AsIf.GPU.PTX64.Math64.TrigPublic
import AsIf.GPU.PTX64.Math64.TrigSide

/-!
The six circular functions in the PTX text, with the searches of the slow path. `Places` says that
the quotients of the tangents are finite, and `System` what `malloc` and `free` do.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Math64

@[inherit_doc TrigSide.right]
theorem trig_side {W : World} (h : HasMath64 W)
    (limbs : HFulfils W Lib.asif_m64_limbs HSpecs.asif_m64_limbs)
    (order : HFulfils W Lib.asif_m64_order HSpecs.asif_m64_order)
    (free : HFulfils W Lib.asif_m64_free HSpecs.asif_m64_free) :
    HFulfils W Lib.asif_m64_trig_side HSpecs.asif_m64_trig_side :=
  TrigSide.right h limbs (quarter h limbs free) (angle_side h limbs order free) free

@[inherit_doc SinpiSide.right]
theorem sinpi_side {W : World} (h : HasMath64 W)
    (limbs : HFulfils W Lib.asif_m64_limbs HSpecs.asif_m64_limbs)
    (order : HFulfils W Lib.asif_m64_order HSpecs.asif_m64_order)
    (free : HFulfils W Lib.asif_m64_free HSpecs.asif_m64_free) :
    HFulfils W Lib.asif_m64_sinpi_side HSpecs.asif_m64_sinpi_side :=
  SinpiSide.right h limbs (pi h limbs free) mul_limb shr (angle_side h limbs order free) free

@[inherit_doc RatioSide.right]
theorem ratio_side {W : World} (h : HasMath64 W)
    (limbs : HFulfils W Lib.asif_m64_limbs HSpecs.asif_m64_limbs)
    (order : HFulfils W Lib.asif_m64_order HSpecs.asif_m64_order)
    (free : HFulfils W Lib.asif_m64_free HSpecs.asif_m64_free) :
    HFulfils W Lib.asif_m64_ratio_side HSpecs.asif_m64_ratio_side :=
  RatioSide.right h limbs whole (cos_rest h limbs free) copy (sin_rest h limbs free) shr mul_limb
    add order free

@[inherit_doc TanSide.right]
theorem tan_side {W : World} (h : HasMath64 W)
    (limbs : HFulfils W Lib.asif_m64_limbs HSpecs.asif_m64_limbs)
    (order : HFulfils W Lib.asif_m64_order HSpecs.asif_m64_order)
    (free : HFulfils W Lib.asif_m64_free HSpecs.asif_m64_free) :
    HFulfils W Lib.asif_m64_tan_side HSpecs.asif_m64_tan_side :=
  TanSide.right h limbs (quarter h limbs free) (ratio_side h limbs order free) free

@[inherit_doc TanpiSide.right]
theorem tanpi_side {W : World} (h : HasMath64 W)
    (limbs : HFulfils W Lib.asif_m64_limbs HSpecs.asif_m64_limbs)
    (order : HFulfils W Lib.asif_m64_order HSpecs.asif_m64_order)
    (free : HFulfils W Lib.asif_m64_free HSpecs.asif_m64_free) :
    HFulfils W Lib.asif_m64_tanpi_side HSpecs.asif_m64_tanpi_side :=
  TanpiSide.right h limbs (pi h limbs free) mul_limb shr (ratio_side h limbs order free) free

theorem sin_cr {W : World} (h : HasMath64 W) (y : System W) :
    Fulfils W Lib.as_if_sin_cr Specs.as_if_sin_cr :=
  Trig.sin_over h (TrigAbove.right h (trig_side h (limbs h y) (order h y) (free h y)) (more h))

theorem cos_cr {W : World} (h : HasMath64 W) (y : System W) :
    Fulfils W Lib.as_if_cos_cr Specs.as_if_cos_cr :=
  Trig.cos_over h (TrigAbove.right h (trig_side h (limbs h y) (order h y) (free h y)) (more h))

theorem sinpi_cr {W : World} (h : HasMath64 W) (y : System W) :
    Fulfils W Lib.as_if_sinpi_cr Specs.as_if_sinpi_cr :=
  Trig.sinpi_over h (SinpiAbove.right h (sinpi_side h (limbs h y) (order h y) (free h y)) (more h))

theorem cospi_cr {W : World} (h : HasMath64 W) (y : System W) :
    Fulfils W Lib.as_if_cospi_cr Specs.as_if_cospi_cr :=
  Trig.cospi_over h (SinpiAbove.right h (sinpi_side h (limbs h y) (order h y) (free h y)) (more h))

theorem tan_cr (pl : Places) {W : World} (h : HasMath64 W) (y : System W) :
    Fulfils W Lib.as_if_tan_cr Specs.as_if_tan_cr :=
  Trig.tan_over pl h (TanAbove.right h (tan_side h (limbs h y) (order h y) (free h y)) (more h))

theorem tanpi_cr (pl : Places) {W : World} (h : HasMath64 W) (y : System W) :
    Fulfils W Lib.as_if_tanpi_cr Specs.as_if_tanpi_cr :=
  Trig.tanpi_over pl h
    (TanpiAbove.right h (tanpi_side h (limbs h y) (order h y) (free h y)) (more h))

end AsIf.GPU.PTX64.Machine64
