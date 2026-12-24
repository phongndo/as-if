import AsIf.Math64.DefinedAtanpi
import AsIf.Math64.DefinedTrigSide
import AsIf.Math64.Defined.Asinpi

/-! C defines every operation of `kernels/math64/asinpi.h`, for all words. -/

namespace AsIf.Math64
namespace Defined

/-- For all words, also for a wrong guess `c`. -/
theorem asinpi_near_defined (fuel : Nat) (u c : W64) :
    asif_m64_asinpi_near_defined fuel u c = true := by
  unfold asif_m64_asinpi_near_defined
  simp only [mid_defined, mid_bits, sinpi_above_defined, Bool.and_true]

end Defined
open Defined

/-- **`as_if_asinpi_cr` executes no undefined operation**, for every word and number of steps. -/
theorem as_if_asinpi_cr_is_defined (fuel : Nat) (x : W64) :
    as_if_asinpi_cr_defined fuel x = true := by
  unfold as_if_asinpi_cr_defined
  dsimp only
  generalize x &&& 0x7fffffffffffffff#64 = u
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun top => ?_⟩
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun zero => ?_⟩
  simp only [tiny_defined top zero (by decide), atan_core_defined,
    dd_near_defined _ (by decide : 1 ≤ (67#32).toNat) (by decide : (67#32).toNat < 128),
    asinpi_near_defined, Bool.cond_self, Bool.and_true]

end AsIf.Math64
