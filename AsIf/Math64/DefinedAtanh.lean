import AsIf.Math64.DefinedArcCore
import AsIf.Math64.Defined.Atanh

/-! C defines every operation that `kernels/math64/atanh.h` executes, for every argument. -/

namespace AsIf.Math64
open Defined

/-- **`as_if_atanh_cr` executes no undefined operation**, for every word. -/
theorem as_if_atanh_cr_is_defined (fuel : Nat) (x : W64) :
    as_if_atanh_cr_defined fuel x = true := by
  unfold as_if_atanh_cr_defined
  dsimp only
  generalize x &&& 0x7fffffffffffffff#64 = u
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun small => ?_⟩
  rw [Bool.eq_false_iff, Ne, BitVec.ult_iff_lt, BitVec.lt_def, Nat.not_lt] at small
  have h0 : 0 < u.toNat := Nat.lt_of_lt_of_le (by decide) small
  rw [guess_defined, arc_near_defined fuel 4#32 _ h0,
    show asif_m64_atanh_core_defined u = true from log_dd_defined _]
  simp

end AsIf.Math64
