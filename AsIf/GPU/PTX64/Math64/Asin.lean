import AsIf.GPU.PTX64.Math64.Atan
import AsIf.Machine.Math64.Asin

/-! The functions behind the arc sine and the arc cosine in the PTX module. -/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Range AsIf.Math64
open AsIf.Machine.Math64.Atan

ptx_lift asif_m64_acos_near

theorem acos_near {W : World} (h : HasMath64 W)
    (above : Fulfils W Lib.asif_m64_trig_above Specs.asif_m64_trig_above) :
    Fulfils W Lib.asif_m64_acos_near Specs.asif_m64_acos_near := by
  ptx_start asif_m64_acos_near [] [u, left, c]
  obtain ⟨e, l⟩ := near_limit (acos_near_eq u (lo left) c) (Math64.trig_above_mono ..) hp
  extract_lets x1 x2 x3 w4 w5
  rw [show x3 = midArg c from midArg_ptx rfl, show w4 = _ from midBits_61_ptx rfl]
  exact ⟨e, l.symm⟩

ptx_lift asif_m64_asin_near

theorem asin_near {W : World} (h : HasMath64 W)
    (above : Fulfils W Lib.asif_m64_trig_above Specs.asif_m64_trig_above) :
    Fulfils W Lib.asif_m64_asin_near Specs.asif_m64_asin_near := by
  ptx_start asif_m64_asin_near [] [u, c]
  obtain ⟨e, l⟩ := near_limit (asin_near_eq u c) (Math64.trig_above_mono ..) hp
  extract_lets x1 x2 x3 w4 w5
  rw [show x3 = midArg c from midArg_ptx rfl, show w4 = _ from midBits_61_ptx rfl]
  exact ⟨e, l.symm⟩

ptx_lift asif_m64_acospi_near

theorem acospi_near {W : World} (h : HasMath64 W)
    (above : Fulfils W Lib.asif_m64_sinpi_above Specs.asif_m64_sinpi_above) :
    Fulfils W Lib.asif_m64_acospi_near Specs.asif_m64_acospi_near := by
  ptx_start asif_m64_acospi_near [] [u, left, c]
  obtain ⟨e, l⟩ := near_limit (acospi_near_eq u (lo left) c) (Math64.sinpi_above_mono ..) hp
  extract_lets x1 x2 x3 x4 w5 w6
  have a : x3 = midArg c := midArg_ptx rfl
  rw [show x4 = bif lo left == 0#32 then x3 else 0x40000000000000#64 - x3 from rfl, a,
    show w5 = _ from midBits_10_ptx rfl]
  exact ⟨e, l.symm⟩

ptx_lift asif_m64_asinpi_near

theorem asinpi_near {W : World} (h : HasMath64 W)
    (above : Fulfils W Lib.asif_m64_sinpi_above Specs.asif_m64_sinpi_above) :
    Fulfils W Lib.asif_m64_asinpi_near Specs.asif_m64_asinpi_near := by
  ptx_start asif_m64_asinpi_near [] [u, c]
  obtain ⟨e, l⟩ := near_limit (asinpi_near_eq u c) (Math64.sinpi_above_mono ..) hp
  extract_lets x1 x2 x3 x4 w5 w6
  rw [show x4 = midArg c from midArg_ptx rfl, show w5 = _ from midBits_10_ptx rfl]
  exact ⟨e, l.symm⟩

end AsIf.GPU.PTX64.Machine64
