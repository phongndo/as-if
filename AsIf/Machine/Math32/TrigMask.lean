import AsIf.Machine.Math32.Cases

/-!
The mask of a comparison in the low half of a register, whose bit 31 selects in `vblendvps`. The
upper half of the register is not known.
-/

namespace AsIf.Machine.TrigMask

open AsIf.MathCore

/-- Bit 31 of the register is the top bit of its low half. -/
theorem bit_low (u : W64) : lo (u >>> 31) &&& 1#32 = lo u >>> 31 := by
  have := u.isLt
  have l (a : W64) : (lo a).toNat = a.toNat % 2^32 := BitVec.toNat_setWidth ..
  have o (a : W) : (a &&& 1#32).toNat = a.toNat % 2^1 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 1
  apply BitVec.eq_of_toNat_eq
  rw [o, l, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, l, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow]
  omega

theorem top_mask (p : Bool) : (0#32 - bit p) >>> 31 = bit p := by cases p <;> rfl

theorem top_mask_lo (p : Bool) : lo (0#64 - bit64 p) >>> 31 = bit p := by cases p <;> rfl

end AsIf.Machine.TrigMask
