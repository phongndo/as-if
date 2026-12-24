import AsIf.Math64.DefinedAtanCore
import AsIf.Math64.DefinedAtanSide
import AsIf.Math64.DefinedTrigCore
import AsIf.Math64.Defined.Atanpi

/-! C defines every operation of `kernels/math64/atanpi.h`, for all words. -/

namespace AsIf.Math64
namespace Defined

/-- For all words, also for a wrong guess `c`. -/
theorem atanpi_near_defined (fuel : Nat) (u c : W64) :
    asif_m64_atanpi_near_defined fuel u c = true := by
  unfold asif_m64_atanpi_near_defined
  simp only [mid_defined, mid_bits, atanpi_above_defined, Bool.and_true]

/-- The step for tiny numbers behind the tests for large numbers and for 0. -/
theorem tiny_defined {u b : W64} (top : BitVec.ule b u = false) (zero : (u == 0#64) = false)
    (hb : b.toNat ≤ 0x7ff0000000000000) : asif_m64_atanpi_tiny_defined u = true := by
  have top : ¬ b.toNat ≤ u.toNat := of_decide_eq_false top
  refine atanpi_tiny_defined (Nat.pos_of_ne_zero fun h => ?_) (by omega)
  rw [show u = 0#64 from BitVec.eq_of_toNat_eq h] at zero
  exact absurd zero (by decide)

end Defined
open Defined

/-- **`as_if_atanpi_cr` executes no undefined operation**, for every word and number of steps. -/
theorem as_if_atanpi_cr_is_defined (fuel : Nat) (x : W64) :
    as_if_atanpi_cr_defined fuel x = true := by
  unfold as_if_atanpi_cr_defined
  dsimp only
  generalize x &&& 0x7fffffffffffffff#64 = u
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun top => ?_⟩
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun zero => ?_⟩
  simp only [tiny_defined top zero (by decide), atan_word_defined,
    dd_near_defined _ (by decide : 1 ≤ (67#32).toNat) (by decide : (67#32).toNat < 128),
    atanpi_near_defined, Bool.cond_self, Bool.and_true]

end AsIf.Math64
