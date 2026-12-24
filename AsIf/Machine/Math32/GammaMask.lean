import AsIf.Machine.Math32.Cases

/-!
# Three more rules for the gamma functions

`vblendvps` selects with the sign of a mask, which is `0` or `-1`. And the fraction of a float is
tested in a register of 64 bits.
-/

namespace AsIf.Machine.Math32.GammaMask

open AsIf.MathCore

theorem below (p : Bool) : BitVec.slt (0#32 - bit p) 0#32 = p := by cases p <;> rfl

theorem fraction (u : W64) : u &&& 0x7fffff#64 = up (lo u &&& 0x7fffff#32) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_up]
  unfold lo
  rw [BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_setWidth,
    show (0x7fffff#64 : W64).toNat = 2^23 - 1 from rfl,
    show (0x7fffff#32 : W).toNat = 2^23 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem fneg_nan (a : W) : isNaN32 (fneg a) = isNaN32 a := by
  have n : (fneg a).toNat = a.toNat ^^^ 2^31 := BitVec.toNat_xor ..
  show decide (0x7f800000 < (fneg a).toNat % 2^31) = decide (0x7f800000 < a.toNat % 2^31)
  rw [n, Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero]

end AsIf.Machine.Math32.GammaMask
