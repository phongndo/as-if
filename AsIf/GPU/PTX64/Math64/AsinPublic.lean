import AsIf.GPU.PTX64.Math64.Asin
import AsIf.GPU.PTX64.Math64.AtanPublic
import AsIf.Machine.Math64.AsinWays

/-! The public arc sines and arc cosines in the PTX module. -/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Range AsIf.Math64
open AsIf.Machine.Math64.Atan

ptx_lift as_if_asin_cr

theorem asin {W : World} (h : HasMath64 W) (P : Places)
    (above : Fulfils W Lib.asif_m64_trig_above Specs.asif_m64_trig_above) :
    Fulfils W Lib.as_if_asin_cr Specs.as_if_asin_cr := by
  ptx_start as_if_asin_cr [atan_leg, atan_core h, dd_near h, asin_near h above] [x]
  have g := asin_goal P rfl hp
  rw [← ult_field (c := 0x3ff0000000000000#64) rfl rfl,
    ← ult_field (c := 0x3e50000000000000#64) rfl rfl] at g
  rintro v (rfl | ⟨n, n'⟩)
  · simp only [true_and, bits_67]
    exact g
  · rw [nan_ult (c := 0x3ff0000000000000#64) n (by decide), nan_ne 0x3ff0000000000000#64 n rfl]
    exact ⟨nofun, fun _ => ⟨nofun, fun _ =>
      (g.no (nan_ult n' (by decide))).no (nan_ne _ n' rfl)⟩⟩

ptx_lift as_if_acos_cr

theorem acos {W : World} (h : HasMath64 W) (P : Places)
    (above : Fulfils W Lib.asif_m64_trig_above Specs.asif_m64_trig_above) :
    Fulfils W Lib.as_if_acos_cr Specs.as_if_acos_cr := by
  ptx_start as_if_acos_cr [atan_leg, atan_core h, dd_near h, acos_near h above] [x]
  have g := acos_goal P rfl rfl hp
  rw [← ult_field (c := 0x3ff0000000000000#64) rfl rfl] at g
  rintro v (rfl | ⟨n, n'⟩)
  · simp only [true_and, bits_67, lo_bit64]
    exact g
  · rw [nan_ult (c := 0x3ff0000000000000#64) n (by decide), nan_ne 0x3ff0000000000000#64 n rfl]
    exact ⟨nofun, fun _ => ⟨nofun, fun _ =>
      (g.no (nan_ult n' (by decide))).no (nan_ne _ n' rfl)⟩⟩

ptx_lift as_if_asinpi_cr

theorem asinpi {W : World} (h : HasMath64 W) (P : Places)
    (above : Fulfils W Lib.asif_m64_sinpi_above Specs.asif_m64_sinpi_above) :
    Fulfils W Lib.as_if_asinpi_cr Specs.as_if_asinpi_cr := by
  ptx_start as_if_asinpi_cr [atanpi_tiny h, atan_leg, atan_core h, atan_half_turns, dd_near h,
    asinpi_near h above] [x]
  have g := asinpi_goal P rfl hp
  rw [← ult_field (c := 0x3ff0000000000000#64) rfl rfl,
    ← ult_field (c := 0x3db0000000000000#64) rfl rfl,
    ← sign_x86 x _ (by decide)] at g
  rintro v (rfl | ⟨n, n'⟩)
  · simp only [true_and, bits_67]
    exact g
  · rw [nan_ult (c := 0x3ff0000000000000#64) n (by decide), nan_ne 0x3ff0000000000000#64 n rfl]
    exact ⟨nofun, fun _ => ⟨nofun, fun _ =>
      (g.no (nan_ult n' (by decide))).no (nan_ne _ n' rfl)⟩⟩

ptx_lift as_if_acospi_cr

theorem acospi {W : World} (h : HasMath64 W) (P : Places)
    (above : Fulfils W Lib.asif_m64_sinpi_above Specs.asif_m64_sinpi_above) :
    Fulfils W Lib.as_if_acospi_cr Specs.as_if_acospi_cr := by
  ptx_start as_if_acospi_cr [atan_leg, atan_core h, atan_half_turns, dd_near h,
    acospi_near h above] [x]
  have g := acospi_goal P rfl rfl hp
  rw [← ult_field (c := 0x3ff0000000000000#64) rfl rfl,
    show BitVec.ult (x >>> 55 &&& 255#64) 121#64 =
      BitVec.ult (x &&& 0x7fffffffffffffff#64) 0x3c80000000000000#64 from
      Bool.eq_iff_iff.mpr ((below_3c8 rfl).trans (ult_true (b := 0x3c80000000000000#64)).symm)] at g
  rintro v (rfl | ⟨n, n'⟩)
  · simp only [true_and, bits_67, lo_bit64]
    exact g
  · rw [nan_ult (c := 0x3ff0000000000000#64) n (by decide), nan_ne 0x3ff0000000000000#64 n rfl]
    exact ⟨nofun, fun _ => ⟨nofun, fun _ =>
      (g.no (nan_ult n' (by decide))).no (nan_ne _ n' rfl)⟩⟩

end AsIf.GPU.PTX64.Machine64
