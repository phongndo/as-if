import AsIf.Machine.Math32.Cases

/-!
The flags of `cmn x, #c` of AArch64 as conditions on `x` alone: overflow and carry of `x + c`. The
overflow has its four operands in any order.
-/

namespace AsIf.Machine.Cmn

open AsIf.MathCore

theorem msb_nat (x : W) : x.msb = decide (2^31 ≤ x.toNat) := BitVec.msb_eq_decide x

/-- `x + c` overflows for `x` from `2^31 - c` to `2^31 - 1`. -/
theorem over (x : W) (c : Nat) (h : 0 < c ∧ c < 2147483648) :
    BitVec.slt ((x ^^^ x + BitVec.ofNat 32 c) &&&
      (x + BitVec.ofNat 32 c ^^^ BitVec.ofNat 32 c)) 0#32 =
      BitVec.sle (BitVec.ofNat 32 (2147483648 - c)) x := by
  have lt := x.isLt
  have e : (BitVec.ofNat 32 c).toNat = c := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e' : (BitVec.ofNat 32 (2147483648 - c)).toNat = 2147483648 - c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have key : BitVec.sle (BitVec.ofNat 32 (2147483648 - c)) x =
      decide (2147483648 - c ≤ x.toNat ∧ x.toNat < 2^31) := by
    rw [Bool.eq_iff_iff, BitVec.sle_iff_toInt_le, BitVec.toInt_eq_toNat_cond,
      BitVec.toInt_eq_toNat_cond, e', decide_eq_true_eq]
    split <;> split <;> omega
  rw [key, slt_zero, BitVec.msb_and, BitVec.msb_xor, BitVec.msb_xor, msb_nat, msb_nat, msb_nat,
    BitVec.toNat_add, e, show decide (2^31 ≤ c) = false from decide_eq_false (by omega)]
  by_cases a : x.toNat < 2^31
  · rw [show decide (2^31 ≤ x.toNat) = false from decide_eq_false (by omega),
      Nat.mod_eq_of_lt (by omega)]
    by_cases b : 2^31 ≤ x.toNat + c
    · rw [decide_eq_true b, decide_eq_true (by omega)]; rfl
    · rw [decide_eq_false b, decide_eq_false (by omega)]; rfl
  · rw [show decide (2^31 ≤ x.toNat) = true from decide_eq_true (by omega),
      show decide (2147483648 - c ≤ x.toNat ∧ x.toNat < 2^31) = false from
        decide_eq_false (by omega)]
    generalize decide (2^31 ≤ (x.toNat + c) % 2^32) = p
    cases p <;> rfl

section
variable (x : W) (c : Nat) (h : 0 < c ∧ c < 2147483648)
include h
theorem over1 : BitVec.slt ((x + BitVec.ofNat 32 c ^^^ x) &&&
    (x + BitVec.ofNat 32 c ^^^ BitVec.ofNat 32 c)) 0#32 =
      BitVec.sle (BitVec.ofNat 32 (2147483648 - c)) x := by
  rw [BitVec.xor_comm _ x, over x c h]
theorem over2 : BitVec.slt ((x ^^^ x + BitVec.ofNat 32 c) &&&
    (BitVec.ofNat 32 c ^^^ x + BitVec.ofNat 32 c)) 0#32 =
      BitVec.sle (BitVec.ofNat 32 (2147483648 - c)) x := by
  rw [BitVec.xor_comm (BitVec.ofNat 32 c), over x c h]
theorem over3 : BitVec.slt ((x + BitVec.ofNat 32 c ^^^ x) &&&
    (BitVec.ofNat 32 c ^^^ x + BitVec.ofNat 32 c)) 0#32 =
      BitVec.sle (BitVec.ofNat 32 (2147483648 - c)) x := by
  rw [BitVec.xor_comm _ x, over2 x c h]
theorem over4 : BitVec.slt ((x + BitVec.ofNat 32 c ^^^ BitVec.ofNat 32 c) &&&
    (x ^^^ x + BitVec.ofNat 32 c)) 0#32 = BitVec.sle (BitVec.ofNat 32 (2147483648 - c)) x := by
  rw [BitVec.and_comm, over x c h]
theorem over5 : BitVec.slt ((x + BitVec.ofNat 32 c ^^^ BitVec.ofNat 32 c) &&&
    (x + BitVec.ofNat 32 c ^^^ x)) 0#32 = BitVec.sle (BitVec.ofNat 32 (2147483648 - c)) x := by
  rw [BitVec.and_comm, over1 x c h]
theorem over6 : BitVec.slt ((BitVec.ofNat 32 c ^^^ x + BitVec.ofNat 32 c) &&&
    (x ^^^ x + BitVec.ofNat 32 c)) 0#32 = BitVec.sle (BitVec.ofNat 32 (2147483648 - c)) x := by
  rw [BitVec.and_comm, over2 x c h]
theorem over7 : BitVec.slt ((BitVec.ofNat 32 c ^^^ x + BitVec.ofNat 32 c) &&&
    (x + BitVec.ofNat 32 c ^^^ x)) 0#32 = BitVec.sle (BitVec.ofNat 32 (2147483648 - c)) x := by
  rw [BitVec.and_comm, over3 x c h]
end

/-- `x + c` has no carry. -/
theorem carry (x : W) (c : Nat) (h : 0 < c ∧ c < 4294967296) :
    BitVec.ult (up x + BitVec.ofNat 64 c) 0x100000000#64 =
      BitVec.ult x (BitVec.ofNat 32 (4294967296 - c)) := by
  have lt := x.isLt
  rw [Bool.eq_iff_iff, BitVec.ult_iff_toNat_lt, BitVec.ult_iff_toNat_lt, BitVec.toNat_add, toNat_up,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show c < 2^64 by omega),
    Nat.mod_eq_of_lt (show x.toNat + c < 2^64 by omega),
    Nat.mod_eq_of_lt (show 4294967296 - c < 2^32 by omega)]
  change x.toNat + c < 4294967296 ↔ _
  omega

end AsIf.Machine.Cmn
