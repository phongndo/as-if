import AsIf.Math64.DefinedArcCore
import AsIf.Math64.Defined.Acosh

/-! C defines every operation that `kernels/math64/acosh.h` executes, for every argument. -/

namespace AsIf.Math64
open Defined

/-- **`as_if_acosh_cr` executes no undefined operation**, for every word. -/
theorem as_if_acosh_cr_is_defined (fuel : Nat) (x : W64) :
    as_if_acosh_cr_defined fuel x = true := by
  unfold as_if_acosh_cr_defined
  dsimp only
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun large => ?_⟩
  have xl := x.isLt
  rw [Bool.eq_false_iff, Ne, BitVec.ule_iff_toNat_le, Nat.not_le, BitVec.toNat_sub,
    show (0x3fffffffffffffff#64).toNat = 0x3fffffffffffffff from rfl,
    show (0x3ff0000000000001#64).toNat = 0x3ff0000000000001 from rfl] at large
  have h0 : 0 < x.toNat := by omega
  rw [guess_defined, arc_near_defined fuel 3#32 _ h0, ln_twice_defined h0 (by omega),
    show asif_m64_acosh_core_defined x = true from log_dd_defined _]
  simp

end AsIf.Math64
