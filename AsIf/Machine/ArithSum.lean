import AsIf.Machine.ArithWord

/-!
Rules of the simp set `machine_simp` for sums, products and quotients with constants, and for
leading zeros. In a sum the constant comes last and there is one. Bits that do not meet are added,
not joined by `|||`. A division by a constant is `/`, and one by a power of two is a shift.
-/

namespace AsIf.Machine

open AsIf.Math64

/-! ### Sums with several constants -/

theorem float_add_left {w : Nat} (x y c : BitVec w) : x + c + y = x + y + c := by
  rw [BitVec.add_assoc, BitVec.add_comm c, ← BitVec.add_assoc]
theorem mul_sub_left {w : Nat} (x y z : BitVec w) : (x - y) * z = x * z - y * z := by
  rw [← BitVec.add_sub_cancel ((x - y) * z) (y * z), ← BitVec.add_mul, BitVec.sub_add_cancel]
theorem shl_mul' {w : Nat} (x : BitVec w) (n : Nat) : x <<< n = x * BitVec.twoPow w n :=
  BitVec.shiftLeft_eq_mul_twoPow x n

@[machine_simp] theorem add_add_lit (x : W64) (n m : Nat) :
    x + BitVec.ofNat 64 n + BitVec.ofNat 64 m = x + (BitVec.ofNat 64 n + BitVec.ofNat 64 m) :=
  BitVec.add_assoc ..
@[machine_simp] theorem sub_sub_lit (x : W64) (n m : Nat) :
    x - BitVec.ofNat 64 n - BitVec.ofNat 64 m = x - (BitVec.ofNat 64 n + BitVec.ofNat 64 m) :=
  BitVec.sub_sub ..
@[machine_simp] theorem add_sub_lit (x : W64) (n m : Nat) :
    x + BitVec.ofNat 64 n - BitVec.ofNat 64 m = x + (BitVec.ofNat 64 n - BitVec.ofNat 64 m) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
@[machine_simp] theorem sub_add_lit (x : W64) (n m : Nat) :
    x - BitVec.ofNat 64 n + BitVec.ofNat 64 m = x + (BitVec.ofNat 64 m - BitVec.ofNat 64 n) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.add_comm (-BitVec.ofNat 64 n)]
@[machine_simp] theorem add_lit_beq (x : W64) (n m : Nat) :
    (x + BitVec.ofNat 64 n == BitVec.ofNat 64 m) =
      (x == BitVec.ofNat 64 m - BitVec.ofNat 64 n) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, BitVec.eq_sub_iff_add_eq]
@[machine_simp] theorem sub_lit_beq (x : W64) (n m : Nat) :
    (x - BitVec.ofNat 64 n == BitVec.ofNat 64 m) =
      (x == BitVec.ofNat 64 m + BitVec.ofNat 64 n) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, BitVec.sub_eq_iff_eq_add]
@[machine_simp] theorem sub_beq_zero (x y : W64) : (x - y == 0#64) = (x == y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]

@[machine_simp] theorem add_add_lit32 (x : W) (n m : Nat) :
    x + BitVec.ofNat 32 n + BitVec.ofNat 32 m = x + (BitVec.ofNat 32 n + BitVec.ofNat 32 m) :=
  BitVec.add_assoc ..
@[machine_simp] theorem sub_sub_lit32 (x : W) (n m : Nat) :
    x - BitVec.ofNat 32 n - BitVec.ofNat 32 m = x - (BitVec.ofNat 32 n + BitVec.ofNat 32 m) :=
  BitVec.sub_sub ..
@[machine_simp] theorem add_sub_lit32 (x : W) (n m : Nat) :
    x + BitVec.ofNat 32 n - BitVec.ofNat 32 m = x + (BitVec.ofNat 32 n - BitVec.ofNat 32 m) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
@[machine_simp] theorem sub_add_lit32 (x : W) (n m : Nat) :
    x - BitVec.ofNat 32 n + BitVec.ofNat 32 m = x + (BitVec.ofNat 32 m - BitVec.ofNat 32 n) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.add_comm (-BitVec.ofNat 32 n)]
@[machine_simp] theorem add_lit_beq32 (x : W) (n m : Nat) :
    (x + BitVec.ofNat 32 n == BitVec.ofNat 32 m) =
      (x == BitVec.ofNat 32 m - BitVec.ofNat 32 n) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, BitVec.eq_sub_iff_add_eq]
@[machine_simp] theorem sub_lit_beq32 (x : W) (n m : Nat) :
    (x - BitVec.ofNat 32 n == BitVec.ofNat 32 m) =
      (x == BitVec.ofNat 32 m + BitVec.ofNat 32 n) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, BitVec.sub_eq_iff_eq_add]
@[machine_simp] theorem sub_beq_zero32 (x y : W) : (x - y == 0#32) = (x == y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]

@[machine_simp] theorem shr_beq_zero (x : W64) (n : Nat) (h : n < 64) :
    (x >>> n == 0#64) = BitVec.ult x (BitVec.ofNat 64 (2^n)) := by
  have p : 0 < 2^n := Nat.pow_pos (by decide)
  have q : 2^n < 2^64 := Nat.pow_lt_pow_right (by decide) h
  rw [Bool.eq_iff_iff, beq_iff_eq, ← BitVec.toNat_inj, ult_toNat, decide_eq_true_iff,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt q, Nat.zero_mod, Nat.div_eq_zero_iff]
  omega
@[machine_simp] theorem add_lit_shl (x : W64) (n m : Nat) (_ : n < 64) :
    (x + BitVec.ofNat 64 m) <<< n = x <<< n + BitVec.ofNat 64 m <<< n := by
  rw [shl_mul', shl_mul', shl_mul', BitVec.add_mul]
@[machine_simp] theorem sub_lit_shl (x : W64) (n m : Nat) (_ : n < 64) :
    (x - BitVec.ofNat 64 m) <<< n = x <<< n - BitVec.ofNat 64 m <<< n := by
  rw [shl_mul', shl_mul', shl_mul', mul_sub_left]
@[machine_simp] theorem lit_sub_shl (x : W64) (n m : Nat) (_ : n < 64) :
    (BitVec.ofNat 64 m - x) <<< n = BitVec.ofNat 64 m <<< n - x <<< n := by
  rw [shl_mul', shl_mul', shl_mul', mul_sub_left]
@[machine_simp] theorem lit_sub_sub_lit (x : W64) (n m : Nat) :
    BitVec.ofNat 64 n - x - BitVec.ofNat 64 m = (BitVec.ofNat 64 n - BitVec.ofNat 64 m) - x := by
  rw [BitVec.sub_sub, BitVec.add_comm, ← BitVec.sub_sub]
@[machine_simp] theorem lit_sub_add_lit (x : W64) (n m : Nat) :
    BitVec.ofNat 64 n - x + BitVec.ofNat 64 m = (BitVec.ofNat 64 n + BitVec.ofNat 64 m) - x := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, float_add_left]
@[machine_simp] theorem lit_sub_add (x : W64) (n m : Nat) :
    BitVec.ofNat 64 n - (x + BitVec.ofNat 64 m) = (BitVec.ofNat 64 n - BitVec.ofNat 64 m) - x := by
  rw [BitVec.add_comm, BitVec.sub_sub]
@[machine_simp] theorem lit_sub_sub (x : W64) (n m : Nat) :
    BitVec.ofNat 64 n - (x - BitVec.ofNat 64 m) = (BitVec.ofNat 64 n + BitVec.ofNat 64 m) - x := by
  rw [BitVec.sub_eq_iff_eq_add]
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

@[machine_simp] theorem shr_beq_zero32 (x : W) (n : Nat) (h : n < 32) :
    (x >>> n == 0#32) = BitVec.ult x (BitVec.ofNat 32 (2^n)) := by
  have p : 0 < 2^n := Nat.pow_pos (by decide)
  have q : 2^n < 2^32 := Nat.pow_lt_pow_right (by decide) h
  rw [Bool.eq_iff_iff, beq_iff_eq, ← BitVec.toNat_inj, ult_toNat, decide_eq_true_iff,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt q, Nat.zero_mod, Nat.div_eq_zero_iff]
  omega
@[machine_simp] theorem add_lit_shl32 (x : W) (n m : Nat) (_ : n < 32) :
    (x + BitVec.ofNat 32 m) <<< n = x <<< n + BitVec.ofNat 32 m <<< n := by
  rw [shl_mul', shl_mul', shl_mul', BitVec.add_mul]
@[machine_simp] theorem sub_lit_shl32 (x : W) (n m : Nat) (_ : n < 32) :
    (x - BitVec.ofNat 32 m) <<< n = x <<< n - BitVec.ofNat 32 m <<< n := by
  rw [shl_mul', shl_mul', shl_mul', mul_sub_left]
@[machine_simp] theorem lit_sub_shl32 (x : W) (n m : Nat) (_ : n < 32) :
    (BitVec.ofNat 32 m - x) <<< n = BitVec.ofNat 32 m <<< n - x <<< n := by
  rw [shl_mul', shl_mul', shl_mul', mul_sub_left]
@[machine_simp] theorem lit_sub_sub_lit32 (x : W) (n m : Nat) :
    BitVec.ofNat 32 n - x - BitVec.ofNat 32 m = (BitVec.ofNat 32 n - BitVec.ofNat 32 m) - x := by
  rw [BitVec.sub_sub, BitVec.add_comm, ← BitVec.sub_sub]
@[machine_simp] theorem lit_sub_add_lit32 (x : W) (n m : Nat) :
    BitVec.ofNat 32 n - x + BitVec.ofNat 32 m = (BitVec.ofNat 32 n + BitVec.ofNat 32 m) - x := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, float_add_left]
@[machine_simp] theorem lit_sub_add32 (x : W) (n m : Nat) :
    BitVec.ofNat 32 n - (x + BitVec.ofNat 32 m) = (BitVec.ofNat 32 n - BitVec.ofNat 32 m) - x := by
  rw [BitVec.add_comm, BitVec.sub_sub]
@[machine_simp] theorem lit_sub_sub32 (x : W) (n m : Nat) :
    BitVec.ofNat 32 n - (x - BitVec.ofNat 32 m) = (BitVec.ofNat 32 n + BitVec.ofNat 32 m) - x := by
  rw [BitVec.sub_eq_iff_eq_add]
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem float_add_right {w : Nat} (x y c : BitVec w) : x + (y + c) = x + y + c :=
  (BitVec.add_assoc ..).symm
theorem float_sub_left {w : Nat} (x y c : BitVec w) : x - c + y = x + y - c := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, float_add_left]
theorem float_sub_right {w : Nat} (x y c : BitVec w) : x + (y - c) = x + y - c := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
theorem float_lit_right {w : Nat} (x y c : BitVec w) : x + (c - y) = x - y + c := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_comm c, BitVec.add_assoc]
theorem float_lit_left {w : Nat} (x y c : BitVec w) : c - y + x = x - y + c := by
  rw [BitVec.add_comm, float_lit_right]
theorem float_diff_add {w : Nat} (x y c : BitVec w) : x + c - y = x - y + c := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, float_add_left]
theorem float_diff_sub {w : Nat} (x y c : BitVec w) : x - c - y = x - y - c := by
  rw [BitVec.sub_sub, BitVec.sub_sub, BitVec.add_comm]
theorem float_minus_add {w : Nat} (x y c : BitVec w) : x - (y + c) = x - y - c :=
  (BitVec.sub_sub ..).symm
theorem float_minus_sub {w : Nat} (x y c : BitVec w) : x - (y - c) = x - y + c := by
  rw [BitVec.sub_eq_add_neg y, float_minus_add, BitVec.sub_eq_add_neg _ (-c), BitVec.neg_neg]

/-- Bits that do not meet: the sum, not `|||`. -/
theorem or_eq_add {w : Nat} {x y : BitVec w} (h : x &&& y = 0#w) : x ||| y = x + y :=
  (BitVec.add_eq_or_of_and_eq_zero x y h).symm

@[machine_simp] theorem or_lit_sum (x : W64) (n m : Nat)
    (h : BitVec.ofNat 64 n &&& BitVec.ofNat 64 m = 0#64) :
    x &&& BitVec.ofNat 64 n ||| BitVec.ofNat 64 m = (x &&& BitVec.ofNat 64 n) + BitVec.ofNat 64 m :=
  or_eq_add (by rw [BitVec.and_assoc, h, BitVec.and_zero])
@[machine_simp] theorem or_masks_sum (x y : W64) (n m : Nat)
    (h : BitVec.ofNat 64 n &&& BitVec.ofNat 64 m = 0#64) :
    x &&& BitVec.ofNat 64 n ||| y &&& BitVec.ofNat 64 m =
      (x &&& BitVec.ofNat 64 n) + (y &&& BitVec.ofNat 64 m) :=
  or_eq_add (by
    rw [BitVec.and_assoc, ← BitVec.and_assoc _ y, BitVec.and_comm _ y, BitVec.and_assoc y, h,
      BitVec.and_zero, BitVec.and_zero])
@[machine_simp] theorem low_byte (x y : W64) (n : Nat) (h : n % 256 = 0) :
    (x &&& BitVec.ofNat 64 n) + y &&& 255#64 = y &&& 255#64 := by
  have e : ∀ v : W64, (v &&& 255#64).toNat = v.toNat % 256 := fun v => by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 8
  have z : (x &&& BitVec.ofNat 64 n).toNat % 256 = 0 := by
    rw [← e, BitVec.and_assoc]
    have : BitVec.ofNat 64 n &&& 255#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [e, BitVec.toNat_ofNat]
      exact (Nat.mod_mod_of_dvd n (by decide : 256 ∣ 2^64)).trans h
    rw [this, BitVec.and_zero]; rfl
  apply BitVec.eq_of_toNat_eq
  rw [e, e, BitVec.toNat_add]
  omega
@[machine_simp] theorem low_byte32 (x y : W) (n : Nat) (h : n % 256 = 0) :
    (x &&& BitVec.ofNat 32 n) + y &&& 255#32 = y &&& 255#32 := by
  have e : ∀ v : W, (v &&& 255#32).toNat = v.toNat % 256 := fun v => by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 8
  have z : (x &&& BitVec.ofNat 32 n).toNat % 256 = 0 := by
    rw [← e, BitVec.and_assoc]
    have : BitVec.ofNat 32 n &&& 255#32 = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [e, BitVec.toNat_ofNat]
      exact (Nat.mod_mod_of_dvd n (by decide : 256 ∣ 2^32)).trans h
    rw [this, BitVec.and_zero]; rfl
  apply BitVec.eq_of_toNat_eq
  rw [e, e, BitVec.toNat_add]
  omega
theorem shl_and_low (x y : W64) (n m : Nat) (h : m < 2^n) :
    x <<< n &&& (y &&& BitVec.ofNat 64 m) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    BitVec.getLsbD_zero]
  by_cases l : i < n
  · simp [l]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp
@[machine_simp] theorem or_shl_low (x y : W64) (n m : Nat) (h : m < 2^n) :
    x <<< n ||| y &&& BitVec.ofNat 64 m = x <<< n + (y &&& BitVec.ofNat 64 m) :=
  or_eq_add (shl_and_low x y n m h)
@[machine_simp] theorem or_low_shl (x y : W64) (n m : Nat) (h : m < 2^n) :
    y &&& BitVec.ofNat 64 m ||| x <<< n = x <<< n + (y &&& BitVec.ofNat 64 m) := by
  rw [BitVec.or_comm, or_shl_low x y n m h]
@[machine_simp] theorem or_shl_lit (x : W64) (n m : Nat) (h : m < 2^n) :
    x <<< n ||| BitVec.ofNat 64 m = x <<< n + BitVec.ofNat 64 m := by
  have := or_shl_low x (BitVec.ofNat 64 m) n m h
  rwa [BitVec.and_self] at this

@[machine_simp] theorem or_lit_sum32 (x : W) (n m : Nat)
    (h : BitVec.ofNat 32 n &&& BitVec.ofNat 32 m = 0#32) :
    x &&& BitVec.ofNat 32 n ||| BitVec.ofNat 32 m = (x &&& BitVec.ofNat 32 n) + BitVec.ofNat 32 m :=
  or_eq_add (by rw [BitVec.and_assoc, h, BitVec.and_zero])
@[machine_simp] theorem or_masks_sum32 (x y : W) (n m : Nat)
    (h : BitVec.ofNat 32 n &&& BitVec.ofNat 32 m = 0#32) :
    x &&& BitVec.ofNat 32 n ||| y &&& BitVec.ofNat 32 m =
      (x &&& BitVec.ofNat 32 n) + (y &&& BitVec.ofNat 32 m) :=
  or_eq_add (by
    rw [BitVec.and_assoc, ← BitVec.and_assoc _ y, BitVec.and_comm _ y, BitVec.and_assoc y, h,
      BitVec.and_zero, BitVec.and_zero])
theorem shl_and_low32 (x y : W) (n m : Nat) (h : m < 2^n) :
    x <<< n &&& (y &&& BitVec.ofNat 32 m) = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    BitVec.getLsbD_zero]
  by_cases l : i < n
  · simp [l]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp
@[machine_simp] theorem or_shl_low32 (x y : W) (n m : Nat) (h : m < 2^n) :
    x <<< n ||| y &&& BitVec.ofNat 32 m = x <<< n + (y &&& BitVec.ofNat 32 m) :=
  or_eq_add (shl_and_low32 x y n m h)
@[machine_simp] theorem or_low_shl32 (x y : W) (n m : Nat) (h : m < 2^n) :
    y &&& BitVec.ofNat 32 m ||| x <<< n = x <<< n + (y &&& BitVec.ofNat 32 m) := by
  rw [BitVec.or_comm, or_shl_low32 x y n m h]
@[machine_simp] theorem or_shl_lit32 (x : W) (n m : Nat) (h : m < 2^n) :
    x <<< n ||| BitVec.ofNat 32 m = x <<< n + BitVec.ofNat 32 m := by
  have := or_shl_low32 x (BitVec.ofNat 32 m) n m h
  rwa [BitVec.and_self] at this

/-- A mask goes to the outside of a shift by a constant. -/
@[machine_simp] theorem and_shr_lit (x : W64) (m n : Nat) (_ : n < 64) :
    (x &&& BitVec.ofNat 64 m) >>> n = x >>> n &&& BitVec.ofNat 64 m >>> n :=
  BitVec.ushiftRight_and_distrib ..
@[machine_simp] theorem and_shl_lit (x : W64) (m n : Nat) (_ : n < 64) :
    (x &&& BitVec.ofNat 64 m) <<< n = x <<< n &&& BitVec.ofNat 64 m <<< n :=
  BitVec.shiftLeft_and_distrib ..
@[machine_simp] theorem mask_sum_shr (x : W64) (m c n : Nat) (_ : n < 64)
    (h : BitVec.ofNat 64 m &&& BitVec.ofNat 64 c = 0#64) :
    ((x &&& BitVec.ofNat 64 m) + BitVec.ofNat 64 c) >>> n =
      (x >>> n &&& BitVec.ofNat 64 m >>> n) + BitVec.ofNat 64 c >>> n := by
  have d : (x &&& BitVec.ofNat 64 m) &&& BitVec.ofNat 64 c = 0#64 := by
    rw [BitVec.and_assoc, h, BitVec.and_zero]
  have e : (x >>> n &&& BitVec.ofNat 64 m >>> n) &&& BitVec.ofNat 64 c >>> n = 0#64 := by
    rw [← BitVec.ushiftRight_and_distrib, ← BitVec.ushiftRight_and_distrib, d,
      BitVec.zero_ushiftRight]
  rw [← or_eq_add d, ← or_eq_add e, BitVec.ushiftRight_or_distrib, BitVec.ushiftRight_and_distrib]
/-- A mask that drops nothing. -/
@[machine_simp] theorem shr_mask (x : W64) (m n : Nat) (_ : n < 64)
    (h : BitVec.allOnes 64 >>> n &&& BitVec.ofNat 64 m = BitVec.allOnes 64 >>> n) :
    x >>> n &&& BitVec.ofNat 64 m = x >>> n := by
  rw [← BitVec.and_allOnes (x := x), BitVec.ushiftRight_and_distrib, BitVec.and_assoc, h]
@[machine_simp] theorem shl_mask (x : W64) (m n : Nat) (_ : n < 64)
    (h : BitVec.allOnes 64 <<< n &&& BitVec.ofNat 64 m = BitVec.allOnes 64 <<< n) :
    x <<< n &&& BitVec.ofNat 64 m = x <<< n := by
  rw [← BitVec.and_allOnes (x := x), BitVec.shiftLeft_and_distrib, BitVec.and_assoc, h]
@[machine_simp] theorem sar_cond_zero (p : Bool) (x : W64) (n : Nat) :
    (bif p then 0#64 else x.sshiftRight n) = (bif p then 0#64 else x).sshiftRight n := by
  cases p
  · rfl
  · exact BitVec.zero_sshiftRight.symm
@[machine_simp] theorem sar_cond_zero' (p : Bool) (x : W64) (n : Nat) :
    (bif p then x.sshiftRight n else 0#64) = (bif p then x else 0#64).sshiftRight n := by
  cases p
  · exact BitVec.zero_sshiftRight.symm
  · rfl

/-- A mask goes to the outside of a shift by a constant. -/
@[machine_simp] theorem and_shr_lit32 (x : W) (m n : Nat) (_ : n < 32) :
    (x &&& BitVec.ofNat 32 m) >>> n = x >>> n &&& BitVec.ofNat 32 m >>> n :=
  BitVec.ushiftRight_and_distrib ..
@[machine_simp] theorem and_shl_lit32 (x : W) (m n : Nat) (_ : n < 32) :
    (x &&& BitVec.ofNat 32 m) <<< n = x <<< n &&& BitVec.ofNat 32 m <<< n :=
  BitVec.shiftLeft_and_distrib ..
@[machine_simp] theorem mask_sum_shr32 (x : W) (m c n : Nat) (_ : n < 32)
    (h : BitVec.ofNat 32 m &&& BitVec.ofNat 32 c = 0#32) :
    ((x &&& BitVec.ofNat 32 m) + BitVec.ofNat 32 c) >>> n =
      (x >>> n &&& BitVec.ofNat 32 m >>> n) + BitVec.ofNat 32 c >>> n := by
  have d : (x &&& BitVec.ofNat 32 m) &&& BitVec.ofNat 32 c = 0#32 := by
    rw [BitVec.and_assoc, h, BitVec.and_zero]
  have e : (x >>> n &&& BitVec.ofNat 32 m >>> n) &&& BitVec.ofNat 32 c >>> n = 0#32 := by
    rw [← BitVec.ushiftRight_and_distrib, ← BitVec.ushiftRight_and_distrib, d,
      BitVec.zero_ushiftRight]
  rw [← or_eq_add d, ← or_eq_add e, BitVec.ushiftRight_or_distrib, BitVec.ushiftRight_and_distrib]
/-- A mask that drops nothing. -/
@[machine_simp] theorem shr_mask32 (x : W) (m n : Nat) (_ : n < 32)
    (h : BitVec.allOnes 32 >>> n &&& BitVec.ofNat 32 m = BitVec.allOnes 32 >>> n) :
    x >>> n &&& BitVec.ofNat 32 m = x >>> n := by
  rw [← BitVec.and_allOnes (x := x), BitVec.ushiftRight_and_distrib, BitVec.and_assoc, h]
@[machine_simp] theorem shl_mask32 (x : W) (m n : Nat) (_ : n < 32)
    (h : BitVec.allOnes 32 <<< n &&& BitVec.ofNat 32 m = BitVec.allOnes 32 <<< n) :
    x <<< n &&& BitVec.ofNat 32 m = x <<< n := by
  rw [← BitVec.and_allOnes (x := x), BitVec.shiftLeft_and_distrib, BitVec.and_assoc, h]
@[machine_simp] theorem sar_cond_zero32 (p : Bool) (x : W) (n : Nat) :
    (bif p then 0#32 else x.sshiftRight n) = (bif p then 0#32 else x).sshiftRight n := by
  cases p
  · rfl
  · exact BitVec.zero_sshiftRight.symm
@[machine_simp] theorem sar_cond_zero'32 (p : Bool) (x : W) (n : Nat) :
    (bif p then x.sshiftRight n else 0#32) = (bif p then x else 0#32).sshiftRight n := by
  cases p
  · exact BitVec.zero_sshiftRight.symm
  · rfl

/-! ### Remainders -/

theorem sub_mul_div {w : Nat} (x d : BitVec w) : x - x / d * d = x % d := by
  apply BitVec.eq_of_toNat_eq
  have h := Nat.div_add_mod x.toNat d.toNat
  have hx := x.isLt
  have e : (x / d * d).toNat = d.toNat * (x.toNat / d.toNat) := by
    rw [BitVec.toNat_mul, BitVec.toNat_udiv, Nat.mul_comm]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_sub, e, BitVec.toNat_umod]
  generalize d.toNat * (x.toNat / d.toNat) = q at *
  rw [show 2^w - q + x.toNat = 2^w + x.toNat % d.toNat by omega, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (by omega)

attribute [machine_simp] sub_mul_div BitVec.reduceAllOnes

/-- A product with a small constant, made of shifts and sums. -/
theorem shl_mul {w : Nat} (x : BitVec w) (n : Nat) : x <<< n = x * BitVec.ofNat w (2^n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]; congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_twoPow, BitVec.toNat_ofNat]

@[machine_simp] theorem times3 (x : W64) : x + x <<< 1 = x * 3#64 := by
  rw [shl_mul]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega
@[machine_simp] theorem times5 (x : W64) : x + x <<< 2 = x * 5#64 := by
  rw [shl_mul]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega
@[machine_simp] theorem times9 (x : W64) : x + x <<< 3 = x * 9#64 := by
  rw [shl_mul]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega
@[machine_simp] theorem shl_times (x : W64) (n m : Nat) :
    x <<< n * BitVec.ofNat 64 m = x * (BitVec.ofNat 64 (2^n) * BitVec.ofNat 64 m) := by
  rw [shl_mul, BitVec.mul_assoc]
@[machine_simp] theorem times_shl (x : W64) (n m : Nat) :
    (x * BitVec.ofNat 64 m) <<< n = x * (BitVec.ofNat 64 m * BitVec.ofNat 64 (2^n)) := by
  rw [shl_mul, BitVec.mul_assoc]
@[machine_simp] theorem times_times (x : W64) (n m : Nat) :
    x * BitVec.ofNat 64 n * BitVec.ofNat 64 m = x * (BitVec.ofNat 64 n * BitVec.ofNat 64 m) :=
  BitVec.mul_assoc ..
@[machine_simp] theorem udiv_2 (x : W64) : x / 2#64 = x >>> 1 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
@[machine_simp] theorem udiv_64 (x : W64) : x / 64#64 = x >>> 6 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
@[machine_simp] theorem urem_2 (x : W64) : x % 2#64 = x &&& 1#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_and]; exact (Nat.and_two_pow_sub_one_eq_mod _ 1).symm
@[machine_simp] theorem urem_64 (x : W64) : x % 64#64 = x &&& 63#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_and]; exact (Nat.and_two_pow_sub_one_eq_mod _ 6).symm

@[machine_simp] theorem times332 (x : W) : x + x <<< 1 = x * 3#32 := by
  rw [shl_mul]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega
@[machine_simp] theorem times532 (x : W) : x + x <<< 2 = x * 5#32 := by
  rw [shl_mul]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega
@[machine_simp] theorem times932 (x : W) : x + x <<< 3 = x * 9#32 := by
  rw [shl_mul]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega
@[machine_simp] theorem shl_times32 (x : W) (n m : Nat) :
    x <<< n * BitVec.ofNat 32 m = x * (BitVec.ofNat 32 (2^n) * BitVec.ofNat 32 m) := by
  rw [shl_mul, BitVec.mul_assoc]
@[machine_simp] theorem times_shl32 (x : W) (n m : Nat) :
    (x * BitVec.ofNat 32 m) <<< n = x * (BitVec.ofNat 32 m * BitVec.ofNat 32 (2^n)) := by
  rw [shl_mul, BitVec.mul_assoc]
@[machine_simp] theorem times_times32 (x : W) (n m : Nat) :
    x * BitVec.ofNat 32 n * BitVec.ofNat 32 m = x * (BitVec.ofNat 32 n * BitVec.ofNat 32 m) :=
  BitVec.mul_assoc ..
@[machine_simp] theorem udiv_232 (x : W) : x / 2#32 = x >>> 1 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
@[machine_simp] theorem udiv_6432 (x : W) : x / 64#32 = x >>> 6 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
@[machine_simp] theorem urem_232 (x : W) : x % 2#32 = x &&& 1#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_and]; exact (Nat.and_two_pow_sub_one_eq_mod _ 1).symm
@[machine_simp] theorem urem_6432 (x : W) : x % 64#32 = x &&& 63#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_and]; exact (Nat.and_two_pow_sub_one_eq_mod _ 6).symm

/-! ### Leading zeros. `clzll` has no meaning for zero in C, and the machine gives 64. -/

theorem clz64_toNat (x : W64) : (clz64 x).toNat = if x = 0#64 then 64 else 63 - x.toNat.log2 := by
  have hx := x.isLt
  unfold clz64 Un.eval
  dsimp only
  rw [Nat.mod_eq_of_lt hx]
  by_cases h : x = 0#64
  · subst h; rfl
  · have n : x.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
    rw [show Nat.beq x.toNat 0 = false from beq_eq_false_iff_ne.mpr n, Bool.cond_false,
      ite_eq_right h, BitVec.toNat_ofNat]
    omega

theorem clzll_toNat (x : W64) : (clzll x).toNat = 63 - x.toNat.log2 := by
  unfold MathCore.clzll
  rw [BitVec.toNat_ofNat]; omega

theorem clzll_lt (x : W64) : (clzll x).toNat < 64 := by rw [clzll_toNat]; omega

theorem clz64_one : clz64 1#64 = 63#64 := by decide +kernel
theorem clz64_ones : clz64 0xffffffffffffffff#64 = 0#64 := by decide +kernel
theorem clz64_zero : clz64 0#64 = 64#64 := rfl

theorem clz64_up {x : W64} (h : x ≠ 0#64) : clz64 x = up (clzll x) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_up, clz64_toNat, ite_eq_right h, clzll_toNat]

theorem lo_clz64 {x : W64} (h : x ≠ 0#64) : lo (clz64 x) = clzll x := by rw [clz64_up h, lo_up]

/-- `bsr` gives the position of the top bit. -/
theorem clz64_xor {x : W64} (h : x ≠ 0#64) : clz64 x ^^^ 63#64 = 63#64 - up (clzll x) := by
  rw [clz64_up h]
  have b : ∀ i : Fin 64, (up (BitVec.ofNat 32 i)) ^^^ 63#64 = 63#64 - up (BitVec.ofNat 32 i) := by
    decide +kernel
  have := b ⟨(clzll x).toNat, clzll_lt x⟩
  simpa using this

theorem sext_small {a : W} (h : a.toNat < 2147483648) : a.signExtend 64 = up a := by
  unfold up
  exact BitVec.signExtend_eq_setWidth_of_msb_false
    (by rw [msb_nat32]; exact decide_eq_false (by omega))

@[machine_simp] theorem sext_clzll (x : W64) : (clzll x).signExtend 64 = up (clzll x) :=
  sext_small (Nat.lt_trans (clzll_lt x) (by decide))

@[machine_simp] theorem clz64_beq (x : W64) : (clz64 x == 64#64) = (x == 0#64) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, clz64_toNat]
  by_cases h : x = 0#64
  · simp [h]
  · rw [ite_eq_right h]
    simp only [BitVec.toNat_ofNat]
    exact iff_of_false (by omega) h

@[machine_simp] theorem clz64_shr (x : W64) : clz64 x >>> 6 = bit64 (x == 0#64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, clz64_toNat, bit64_toNat]
  by_cases h : x = 0#64
  · subst h; rfl
  · rw [ite_eq_right h, beq_eq_false_iff_ne.mpr h, Bool.toNat_false]
    omega

/-! ### Constants to the right of comparisons -/

theorem ult_swap (x : W64) (n : Nat) (h : Nat.blt n 18446744073709551615 = true) :
    BitVec.ult (BitVec.ofNat 64 n) x = !BitVec.ult x (BitVec.ofNat 64 (n + 1)) :=
  lit_ult x n (Nat.blt_eq.mp h)
theorem slt_swap (x : W64) (n : Nat)
    (h : (n != 9223372036854775807 && Nat.blt n 18446744073709551616) = true) :
    BitVec.slt (BitVec.ofNat 64 n) x =
      !BitVec.slt x (BitVec.ofNat 64 ((n + 1) % 18446744073709551616)) := by
  rw [Bool.and_eq_true, bne_iff_ne, Nat.blt_eq] at h
  exact lit_slt x n h.1 h.2

theorem ult_swap32 (x : W) (n : Nat) (h : Nat.blt n 4294967295 = true) :
    BitVec.ult (BitVec.ofNat 32 n) x = !BitVec.ult x (BitVec.ofNat 32 (n + 1)) :=
  lit_ult32 x n (Nat.blt_eq.mp h)
theorem slt_swap32 (x : W) (n : Nat) (h : (n != 2147483647 && Nat.blt n 4294967296) = true) :
    BitVec.slt (BitVec.ofNat 32 n) x = !BitVec.slt x (BitVec.ofNat 32 ((n + 1) % 4294967296)) := by
  rw [Bool.and_eq_true, bne_iff_ne, Nat.blt_eq] at h
  exact lit_slt32 x n h.1 h.2

theorem beq_swap {w : Nat} (x y : BitVec w) : (x == y) = (y == x) := BEq.comm

namespace Simproc
open Lean Meta Simp

/-- `c < x` for a constant `c` is the negation of `x < c + 1`. The last constant has no next one. -/
def swapLess (e : Expr) (c32 c64 : Name) (last : Nat → Nat) : SimpM Step := do
  let #[we, a, b] := e.getAppArgs | return .continue
  let some n := lit? a | return .continue
  if (lit? b).isSome then return .continue
  let some w := we.nat? | return .continue
  unless (w = 32 || w = 64) && n < 2^w && n ≠ last w do return .continue
  let next := mkApp2 (mkConst ``BitVec.ofNat) we (mkNatLit ((n + 1) % 2^w))
  let r := mkApp (mkConst ``not) (mkApp3 e.getAppFn we b next)
  let h := mkApp3 (mkConst (if w = 32 then c32 else c64)) b (mkNatLit n) reflBoolTrue
  return .visit { expr := r, proof? := ← mkExpectedTypeHint h (← mkEq e r) }

simproc_decl swapUlt (BitVec.ult _ _) :=
  fun e => swapLess e ``ult_swap32 ``ult_swap fun w => 2^w - 1
simproc_decl swapSlt (BitVec.slt _ _) :=
  fun e => swapLess e ``slt_swap32 ``slt_swap fun w => 2^(w-1) - 1
simproc_decl swapBeq ((_ : BitVec _) == _) := fun e => swap e ``beq_swap

/-- The parts of `a + c` or `a - c` for a constant `c`, and of `c - a`. -/
inductive Lit where | add | sub | from | none

def litForm (e : Expr) : Lit × Expr × Expr :=
  let has (e : Expr) := (lit? e).isSome
  if e.isAppOfArity ``HAdd.hAdd 6 && has e.appArg! then (.add, e.appFn!.appArg!, e.appArg!)
  else if e.isAppOfArity ``HSub.hSub 6 && has e.appArg! then (.sub, e.appFn!.appArg!, e.appArg!)
  else if e.isAppOfArity ``HSub.hSub 6 && has e.appFn!.appArg! then
    (.from, e.appArg!, e.appFn!.appArg!)
  else (.none, e, e)

def byLemma (name : Name) (args : Array Expr) : SimpM Step := do
  let h ← mkAppM name args
  let some (_, _, r) := (← inferType h).eq? | return .continue
  return .visit { expr := r, proof? := h }

/-- A constant in a sum moves to the end. -/
simproc_decl floatAdd ((_ : BitVec _) + _) := fun e => do
  let a := e.appFn!.appArg!
  let b := e.appArg!
  if (lit? a).isSome || (lit? b).isSome then return .continue
  match litForm a, litForm b with
  | (.add, x, c), _ => byLemma ``float_add_left #[x, b, c]
  | (.sub, x, c), _ => byLemma ``float_sub_left #[x, b, c]
  | _, (.add, y, c) => byLemma ``float_add_right #[a, y, c]
  | _, (.sub, y, c) => byLemma ``float_sub_right #[a, y, c]
  | (.from, y, c), _ => byLemma ``float_lit_left #[b, y, c]
  | _, (.from, y, c) => byLemma ``float_lit_right #[a, y, c]
  | _, _ => return .continue

simproc_decl floatSub ((_ : BitVec _) - _) := fun e => do
  let a := e.appFn!.appArg!
  let b := e.appArg!
  if (lit? a).isSome || (lit? b).isSome then return .continue
  match litForm a, litForm b with
  | (.add, x, c), _ => byLemma ``float_diff_add #[x, b, c]
  | (.sub, x, c), _ => byLemma ``float_diff_sub #[x, b, c]
  | _, (.add, y, c) => byLemma ``float_minus_add #[a, y, c]
  | _, (.sub, y, c) => byLemma ``float_minus_sub #[a, y, c]
  | _, _ => return .continue

attribute [machine_simp] swapUlt swapSlt swapBeq floatAdd floatSub

end Simproc

/-! ### For use by hand

These are no rules of `machine_simp`: they came after the first proofs, whose goals would change. -/

/-- A constant above 32 bits of code. -/
theorem up_or_high (y : W) (n : Nat) (h : 0xffffffff#64 &&& BitVec.ofNat 64 n = 0#64) :
    up y ||| BitVec.ofNat 64 n = up y + BitVec.ofNat 64 n := by
  apply or_eq_add
  have e : up y = up y &&& 0xffffffff#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    unfold up
    rw [BitVec.getLsbD_and, BitVec.getLsbD_setWidth]
    by_cases l : i < 32
    · rw [show (0xffffffff#64).getLsbD i = true from
        (by decide +kernel : ∀ i : Fin 32, (0xffffffff#64).getLsbD i = true) ⟨i, l⟩, Bool.and_true]
    · rw [BitVec.getLsbD_of_ge y i (by omega), Bool.and_false, Bool.false_and]
  rw [e, BitVec.and_assoc, h, BitVec.and_zero]

/-- A bound on the high bits is a bound on the number. -/
theorem shr_ult {w : Nat} (x : BitVec w) (k n : Nat) (h : n * 2^k < 2^w) :
    BitVec.ult (x >>> k) (BitVec.ofNat w n) = BitVec.ult x (BitVec.ofNat w (n * 2^k)) := by
  have p : 0 < 2^k := Nat.pow_pos (by decide)
  have l : n < 2^w := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right n p) h
  rw [ult_toNat, ult_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt l, Nat.mod_eq_of_lt h]
  exact decide_eq_decide.mpr (Nat.div_lt_iff_lt_mul p)

end AsIf.Machine
