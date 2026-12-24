import AsIf.Machine.Glue

/-!
The idioms of compiled integer code, as rewrite rules for the simp set `machine_simp`: words of 32
bits, bytes, comparisons, flags, selections, carries and the amounts of shifts. Each rule starts
from an operation as `machine_goal` prints it. The normal form is this:
* code of 32 bits is `up y` with operations on 32-bit words in `y`, and a byte is `x &&& 255`;
* a constant is the right operand, and `x + c` with a large `c` is `x - c'`;
* a comparison is `a == b`, `BitVec.ult a b` or `BitVec.slt a b` with the smaller constant on the
  right, or the negation of one;
* the top bit of a word is `BitVec.slt x 0`, and the flags after a subtraction are a comparison;
* the amount of a shift is `n.toNat % 64` for the word `n` itself, or `63 - n.toNat % 64`.

A rule with a condition on numbers is for literals. `simp` proves the condition by computing.
-/

namespace AsIf.Machine

open AsIf.Math64

/-! ### Words of 32 bits -/

theorem lo_toNat (x : W64) : (lo x).toNat = x.toNat % 2^32 := BitVec.toNat_setWidth ..

theorem up_bits (a : W) (i : Nat) : (up a).getLsbD i = a.getLsbD i := by
  unfold up
  rw [BitVec.getLsbD_setWidth]
  by_cases h : i < 64
  · rw [decide_eq_true h, Bool.true_and]
  · rw [decide_eq_false h, Bool.false_and, BitVec.getLsbD_of_ge a i (by omega)]

theorem lo_bits (x : W64) (i : Nat) : (lo x).getLsbD i = (decide (i < 32) && x.getLsbD i) :=
  BitVec.getLsbD_setWidth ..

@[machine_simp] theorem lo_not (x : W64) : lo (~~~x) = ~~~(lo x) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  simp only [lo_bits, BitVec.getLsbD_not, h, decide_true, Bool.true_and,
    show i < 64 by omega]

@[machine_simp] theorem lo_shr_up (a : W) (n : Nat) : lo (up a >>> n) = a >>> n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  simp only [lo_bits, BitVec.getLsbD_ushiftRight, h, decide_true, Bool.true_and, up_bits]

@[machine_simp] theorem lo_sar_sext (a : W) (n : Nat) :
    lo ((a.signExtend 64).sshiftRight n) = a.sshiftRight n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  have m : (a.signExtend 64).msb = a.msb := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_signExtend]
    simp
  simp only [lo_bits, BitVec.getLsbD_sshiftRight, h, decide_true, Bool.true_and,
    BitVec.getLsbD_signExtend, m, show ¬ 32 ≤ i by omega, show ¬ 64 ≤ i by omega, decide_false,
    Bool.not_false]
  by_cases h1 : n + i < 32
  · simp [h1, show n + i < 64 by omega]
  · by_cases h2 : n + i < 64 <;> simp [h1, h2]

@[machine_simp] theorem up_lo_and_lit (x : W64) (n : Nat) (h : n < 4294967296) :
    up (lo x &&& BitVec.ofNat 32 n) = x &&& BitVec.ofNat 64 n := by
  rw [← up_ofNat (n := n) h]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and, up_bits, lo_bits]
  by_cases h : i < 32
  · rw [decide_eq_true h, Bool.true_and]
  · rw [BitVec.getLsbD_of_ge (BitVec.ofNat 32 n) i (by omega), Bool.and_false, Bool.and_false]

@[machine_simp] theorem cond_up_lit (p : Bool) (a : W) (n : Nat) (h : n < 4294967296) :
    (bif p then up a else BitVec.ofNat 64 n) = up (bif p then a else BitVec.ofNat 32 n) := by
  rw [← up_ofNat h, up_cond]
@[machine_simp] theorem cond_lit_up (p : Bool) (a : W) (n : Nat) (h : n < 4294967296) :
    (bif p then BitVec.ofNat 64 n else up a) = up (bif p then BitVec.ofNat 32 n else a) := by
  rw [← up_ofNat h, up_cond]

@[machine_simp] theorem up_eq_lit (a : W) (n : Nat) (h : n < 4294967296) :
    (up a = BitVec.ofNat 64 n) = (a = BitVec.ofNat 32 n) := by rw [← up_ofNat h, up_inj]
/-! ### Simple laws -/

attribute [machine_simp] BitVec.and_self BitVec.or_self BitVec.xor_self BitVec.and_zero
  BitVec.zero_and BitVec.or_zero BitVec.zero_or BitVec.xor_zero BitVec.zero_xor BitVec.add_zero
  BitVec.zero_add BitVec.sub_zero BitVec.sub_self BitVec.zero_shiftLeft BitVec.shiftLeft_zero
  BitVec.ushiftRight_zero BitVec.not_not beq_self_eq_true eq_self

/-! ### Constants -/

@[machine_simp] theorem not_lit64 (x : W64) : x ^^^ 0xffffffffffffffff#64 = ~~~x :=
  BitVec.xor_allOnes
@[machine_simp] theorem not_lit32 (a : W) : a ^^^ 0xffffffff#32 = ~~~a := BitVec.xor_allOnes

@[machine_simp] theorem add_big32 (a : W) (n : Nat) (h : 2147483648 ≤ n) (h' : n < 4294967296) :
    a + BitVec.ofNat 32 n = a - BitVec.ofNat 32 (4294967296 - n) := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

@[machine_simp] theorem sub_big (x : W64) (n : Nat) (h : 9223372036854775808 < n)
    (h' : n < 18446744073709551616) :
    x - BitVec.ofNat 64 n = x + BitVec.ofNat 64 (18446744073709551616 - n) := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

@[machine_simp] theorem sub_big32 (a : W) (n : Nat) (h : 2147483648 < n) (h' : n < 4294967296) :
    a - BitVec.ofNat 32 n = a + BitVec.ofNat 32 (4294967296 - n) := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-! ### Bytes -/

@[machine_simp] theorem byte_zext (x : W64) : (x.setWidth 8).setWidth 64 = x &&& 255#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and,
    show (255#64).toNat = 2^8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

@[machine_simp] theorem byte_zext32 (a : W) : (a.setWidth 8).setWidth 32 = a &&& 255#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and,
    show (255#32).toNat = 2^8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

@[machine_simp] theorem byte_or (x y : W64) :
    (x ||| y) &&& 255#64 = (x &&& 255#64) ||| (y &&& 255#64) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, Bool.and_or_distrib_right]
@[machine_simp] theorem byte_xor (x y : W64) :
    (x ^^^ y) &&& 255#64 = (x &&& 255#64) ^^^ (y &&& 255#64) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, Bool.and_xor_distrib_right]
@[machine_simp] theorem and_lit_lit (x : W64) (n m : Nat) :
    x &&& BitVec.ofNat 64 n &&& BitVec.ofNat 64 m =
      x &&& (BitVec.ofNat 64 n &&& BitVec.ofNat 64 m) :=
  BitVec.and_assoc ..
@[machine_simp] theorem and_lit_lit32 (a : W) (n m : Nat) :
    a &&& BitVec.ofNat 32 n &&& BitVec.ofNat 32 m =
      a &&& (BitVec.ofNat 32 n &&& BitVec.ofNat 32 m) :=
  BitVec.and_assoc ..
@[machine_simp] theorem bit64_byte (p : Bool) : bit64 p &&& 255#64 = bit64 p := by cases p <;> rfl
@[machine_simp] theorem bit_byte (p : Bool) : bit p &&& 255#32 = bit p := by cases p <;> rfl

@[machine_simp] theorem bit_beq (p q : Bool) : (bit p == bit q) = (p == q) := by
  cases p <;> cases q <;> rfl
@[machine_simp] theorem bit_beq_one (p : Bool) : (bit p == 1#32) = p := by cases p <;> rfl
@[machine_simp] theorem bit_xor (p q : Bool) : bit p ^^^ bit q = bit (p ^^ q) := by
  cases p <;> cases q <;> rfl
@[machine_simp] theorem bit_or (p q : Bool) : bit p ||| bit q = bit (p || q) := by
  cases p <;> cases q <;> rfl
@[machine_simp] theorem bit_and (p q : Bool) : bit p &&& bit q = bit (p && q) := by
  cases p <;> cases q <;> rfl
@[machine_simp] theorem bit_xor_one (p : Bool) : bit p ^^^ 1#32 = bit (!p) := by cases p <;> rfl
@[machine_simp] theorem bit_and_one (p : Bool) : bit p &&& 1#32 = bit p := by cases p <;> rfl
@[machine_simp] theorem bit_eq_zero (p : Bool) : (bit p = 0#32) = (p = false) := by
  cases p <;> simp [bit, MathCore.bit]
@[machine_simp] theorem bit_inj (p q : Bool) : (bit p = bit q) = (p = q) := by
  cases p <;> cases q <;> simp [bit, MathCore.bit]
@[machine_simp] theorem cond_bit (c p q : Bool) :
    (bif c then bit p else bit q) = bit (bif c then p else q) := by cases c <;> rfl

/-! ### Comparisons -/

theorem ult_toNat {w : Nat} (x y : BitVec w) : BitVec.ult x y = decide (x.toNat < y.toNat) := rfl

@[machine_simp] theorem ule_not {w : Nat} (x y : BitVec w) : BitVec.ule x y = !BitVec.ult y x := by
  unfold BitVec.ule BitVec.ult
  rw [← decide_not]
  exact decide_eq_decide.mpr (by omega)

@[machine_simp] theorem sle_not {w : Nat} (x y : BitVec w) : BitVec.sle x y = !BitVec.slt y x := by
  unfold BitVec.sle BitVec.slt
  rw [← decide_not]
  exact decide_eq_decide.mpr (by omega)

@[machine_simp] theorem ult_or_eq {w : Nat} (x y : BitVec w) :
    (BitVec.ult x y || x == y) = !BitVec.ult y x := by
  rw [Bool.eq_iff_iff, Bool.or_eq_true, beq_iff_eq, ← BitVec.toNat_inj, ult_toNat, ult_toNat,
    ← decide_not, decide_eq_true_iff, decide_eq_true_iff]
  omega

@[machine_simp] theorem eq_or_ult {w : Nat} (x y : BitVec w) :
    (x == y || BitVec.ult x y) = !BitVec.ult y x := by rw [Bool.or_comm, ult_or_eq]

@[machine_simp] theorem not_ult_and_ne {w : Nat} (x y : BitVec w) :
    (!BitVec.ult x y && !x == y) = BitVec.ult y x := by
  rw [← Bool.not_or, ult_or_eq, Bool.not_not]

@[machine_simp] theorem slt_or_eq {w : Nat} (x y : BitVec w) :
    (BitVec.slt x y || x == y) = !BitVec.slt y x := by
  unfold BitVec.slt
  rw [Bool.eq_iff_iff, Bool.or_eq_true, beq_iff_eq, ← BitVec.toInt_inj, ← decide_not,
    decide_eq_true_iff, decide_eq_true_iff]
  omega

@[machine_simp] theorem eq_or_slt {w : Nat} (x y : BitVec w) :
    (x == y || BitVec.slt x y) = !BitVec.slt y x := by rw [Bool.or_comm, slt_or_eq]

@[machine_simp] theorem not_eq_and_not_slt {w : Nat} (x y : BitVec w) :
    (!x == y && !BitVec.slt x y) = BitVec.slt y x := by
  rw [← Bool.not_or, eq_or_slt, Bool.not_not]

@[machine_simp] theorem not_slt_and_not_eq {w : Nat} (x y : BitVec w) :
    (!BitVec.slt x y && !x == y) = BitVec.slt y x := by
  rw [← Bool.not_or, slt_or_eq, Bool.not_not]

theorem lit_ult (x : W64) (n : Nat) (h : n < 18446744073709551615) :
    BitVec.ult (BitVec.ofNat 64 n) x = !BitVec.ult x (BitVec.ofNat 64 (n + 1)) := by
  rw [ult_toNat, ult_toNat, ← decide_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  exact decide_eq_decide.mpr (by omega)

theorem lit_ult32 (a : W) (n : Nat) (h : n < 4294967295) :
    BitVec.ult (BitVec.ofNat 32 n) a = !BitVec.ult a (BitVec.ofNat 32 (n + 1)) := by
  rw [ult_toNat, ult_toNat, ← decide_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  exact decide_eq_decide.mpr (by omega)

@[machine_simp] theorem max_ult (x : W64) : BitVec.ult 18446744073709551615#64 x = false := by
  have := x.isLt
  rw [ult_toNat]
  exact decide_eq_false (by simp only [BitVec.toNat_ofNat]; omega)

@[machine_simp] theorem max_ult32 (a : W) : BitVec.ult 4294967295#32 a = false := by
  have := a.isLt
  rw [ult_toNat]
  exact decide_eq_false (by simp only [BitVec.toNat_ofNat]; omega)

@[machine_simp] theorem ult_one (x : W64) : BitVec.ult x 1#64 = (x == 0#64) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, ← BitVec.toNat_inj, ult_toNat, decide_eq_true_iff]
  simp only [BitVec.toNat_ofNat]
  omega

@[machine_simp] theorem ult_one32 (a : W) : BitVec.ult a 1#32 = (a == 0#32) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, ← BitVec.toNat_inj, ult_toNat, decide_eq_true_iff]
  simp only [BitVec.toNat_ofNat]
  omega

@[machine_simp] theorem ult_zero (x : W64) : BitVec.ult x 0#64 = false := by
  rw [ult_toNat]
  exact decide_eq_false (by simp only [BitVec.toNat_ofNat]; omega)

@[machine_simp] theorem ult_zero32 (a : W) : BitVec.ult a 0#32 = false := by
  rw [ult_toNat]
  exact decide_eq_false (by simp only [BitVec.toNat_ofNat]; omega)

/-- A test for a range is made with the shorter one of the range and the rest. -/
@[machine_simp] theorem range_add (x : W64) (n m : Nat) (h : 9223372036854775808 < m)
    (h' : m < 18446744073709551616) :
    BitVec.ult (x + BitVec.ofNat 64 n) (BitVec.ofNat 64 m) =
      !BitVec.ult (x + BitVec.ofNat 64 ((n + (18446744073709551616 - m)) % 18446744073709551616))
        (BitVec.ofNat 64 (18446744073709551616 - m)) := by
  have := x.isLt
  rw [ult_toNat, ult_toNat, ← decide_not]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  exact decide_eq_decide.mpr (by omega)

@[machine_simp] theorem range_sub (x : W64) (n m : Nat) (h : 9223372036854775808 < m)
    (h' : m < 18446744073709551616) (l : n < 18446744073709551616) :
    BitVec.ult (x - BitVec.ofNat 64 n) (BitVec.ofNat 64 m) =
      !BitVec.ult (x - BitVec.ofNat 64 ((n + m) % 18446744073709551616))
        (BitVec.ofNat 64 (18446744073709551616 - m)) := by
  have := x.isLt
  rw [ult_toNat, ult_toNat, ← decide_not]
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  exact decide_eq_decide.mpr (by omega)

@[machine_simp] theorem range_add32 (a : W) (n m : Nat) (h : 2147483648 < m)
    (h' : m < 4294967296) :
    BitVec.ult (a + BitVec.ofNat 32 n) (BitVec.ofNat 32 m) =
      !BitVec.ult (a + BitVec.ofNat 32 ((n + (4294967296 - m)) % 4294967296))
        (BitVec.ofNat 32 (4294967296 - m)) := by
  have := a.isLt
  rw [ult_toNat, ult_toNat, ← decide_not]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  exact decide_eq_decide.mpr (by omega)

@[machine_simp] theorem range_sub32 (a : W) (n m : Nat) (h : 2147483648 < m)
    (h' : m < 4294967296) (l : n < 4294967296) :
    BitVec.ult (a - BitVec.ofNat 32 n) (BitVec.ofNat 32 m) =
      !BitVec.ult (a - BitVec.ofNat 32 ((n + m) % 4294967296))
        (BitVec.ofNat 32 (4294967296 - m)) := by
  have := a.isLt
  rw [ult_toNat, ult_toNat, ← decide_not]
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  exact decide_eq_decide.mpr (by omega)

theorem xor_zero_iff {w : Nat} {x y : BitVec w} : x ^^^ y = 0#w ↔ x = y := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    have := congrArg (·.getLsbD i) h
    simpa using this
  · rintro rfl; exact BitVec.xor_self

theorem or_zero_iff {w : Nat} {x y : BitVec w} : x ||| y = 0#w ↔ x = 0#w ∧ y = 0#w := by
  constructor
  · intro h
    have g : ∀ i, x.getLsbD i = false ∧ y.getLsbD i = false := fun i => by
      have := congrArg (·.getLsbD i) h
      simpa using this
    exact ⟨BitVec.eq_of_getLsbD_eq fun i _ => by simp [(g i).1],
      BitVec.eq_of_getLsbD_eq fun i _ => by simp [(g i).2]⟩
  · rintro ⟨rfl, rfl⟩; exact BitVec.or_zero

@[machine_simp] theorem xor_beq_zero (x y : W64) : (x ^^^ y == 0#64) = (x == y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, xor_zero_iff]
@[machine_simp] theorem xor_beq_zero32 (x y : W) : (x ^^^ y == 0#32) = (x == y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, xor_zero_iff]
@[machine_simp] theorem or_beq_zero (x y : W64) : (x ||| y == 0#64) = (x == 0#64 && y == 0#64) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq, or_zero_iff]
@[machine_simp] theorem or_beq_zero32 (x y : W) : (x ||| y == 0#32) = (x == 0#32 && y == 0#32) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq, or_zero_iff]

/-! ### The top bit and signed comparisons -/

/-- The overflow of `a - b` with the result `r`, and of `a + b`. The machine finds it from the top
bits of the three words. -/
def subOver {w : Nat} (a b r : BitVec w) : Bool := (a.msb ^^ b.msb) && (a.msb ^^ r.msb)
def addOver {w : Nat} (a b r : BitVec w) : Bool := (a.msb ^^ r.msb) && (b.msb ^^ r.msb)

theorem msb_slt (x : W64) : x.msb = BitVec.slt x 0#64 := by
  unfold BitVec.slt
  rw [BitVec.msb_eq_toInt, BitVec.toInt_zero]
theorem msb_slt32 (x : W) : x.msb = BitVec.slt x 0#32 := by
  unfold BitVec.slt
  rw [BitVec.msb_eq_toInt, BitVec.toInt_zero]

@[machine_simp] theorem fold_msb (x : W64) : x.msb = BitVec.slt x 0#64 := msb_slt x
@[machine_simp] theorem fold_msb32 (x : W) : x.msb = BitVec.slt x 0#32 := msb_slt32 x

theorem top64 (x : W64) : x >>> 63 = bit64 (BitVec.slt x 0#64) := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  rw [← msb_slt, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.msb_eq_decide]
  by_cases h : 2^63 ≤ x.toNat
  · rw [decide_eq_true h]; simp only [bit64, Bool.cond_true, BitVec.toNat_ofNat]; omega
  · rw [decide_eq_false h]; simp only [bit64, Bool.cond_false, BitVec.toNat_ofNat]; omega

theorem top32 (a : W) : a >>> 31 = bit (BitVec.slt a 0#32) := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  rw [← msb_slt32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.msb_eq_decide]
  by_cases h : 2^31 ≤ a.toNat
  · rw [decide_eq_true h]; simp only [bit, MathCore.bit, Bool.cond_true, BitVec.toNat_ofNat]; omega
  · rw [decide_eq_false h]
    simp only [bit, MathCore.bit, Bool.cond_false, BitVec.toNat_ofNat]; omega

attribute [machine_simp low] top64 top32

@[machine_simp] theorem sub_over (x y r : W64) :
    ((x ^^^ y) &&& (x ^^^ r)) >>> 63 = bit64 (subOver x y r) := by
  rw [top64, ← msb_slt, BitVec.msb_and, BitVec.msb_xor, BitVec.msb_xor]; rfl
@[machine_simp] theorem add_over (x y r : W64) :
    ((x ^^^ r) &&& (y ^^^ r)) >>> 63 = bit64 (addOver x y r) := by
  rw [top64, ← msb_slt, BitVec.msb_and, BitVec.msb_xor, BitVec.msb_xor]; rfl
@[machine_simp] theorem subOver_zero (x : W64) : subOver x 0#64 x = false := by
  unfold subOver; rw [Bool.xor_self, Bool.and_false]

@[machine_simp] theorem sub_over32 (x y r : W) :
    ((x ^^^ y) &&& (x ^^^ r)) >>> 31 = bit (subOver x y r) := by
  rw [top32, ← msb_slt32, BitVec.msb_and, BitVec.msb_xor, BitVec.msb_xor]; rfl
@[machine_simp] theorem add_over32 (x y r : W) :
    ((x ^^^ r) &&& (y ^^^ r)) >>> 31 = bit (addOver x y r) := by
  rw [top32, ← msb_slt32, BitVec.msb_and, BitVec.msb_xor, BitVec.msb_xor]; rfl
@[machine_simp] theorem subOver_zero32 (x : W) : subOver x 0#32 x = false := by
  unfold subOver; rw [Bool.xor_self, Bool.and_false]

theorem msb_nat (x : W64) : x.msb = decide (9223372036854775808 ≤ x.toNat) := BitVec.msb_eq_decide x

theorem msb_nat32 (x : W) : x.msb = decide (2147483648 ≤ x.toNat) := BitVec.msb_eq_decide x

theorem slt_flags (x y : W64) : ((x - y).msb ^^ subOver x y (x - y)) = BitVec.slt x y := by
  have hx := x.isLt
  have hy := y.isLt
  have e : (x - y).toNat =
      (18446744073709551616 - y.toNat + x.toNat) % 18446744073709551616 := BitVec.toNat_sub ..
  unfold subOver
  rw [BitVec.slt_eq_ult, ult_toNat, msb_nat x, msb_nat y, msb_nat (x - y), e]
  by_cases h1 : 9223372036854775808 ≤ x.toNat <;> by_cases h2 : 9223372036854775808 ≤ y.toNat <;>
    by_cases h3 : 9223372036854775808 ≤
      (18446744073709551616 - y.toNat + x.toNat) % 18446744073709551616 <;>
    by_cases h4 : x.toNat < y.toNat <;>
    first
    | (exfalso; omega)
    | (simp only [h1, h2, h3, h4]; rfl)

theorem slt_flags32 (x y : W) : ((x - y).msb ^^ subOver x y (x - y)) = BitVec.slt x y := by
  have hx := x.isLt
  have hy := y.isLt
  have e : (x - y).toNat = (4294967296 - y.toNat + x.toNat) % 4294967296 := BitVec.toNat_sub ..
  unfold subOver
  rw [BitVec.slt_eq_ult, ult_toNat, msb_nat32 x, msb_nat32 y, msb_nat32 (x - y), e]
  by_cases h1 : 2147483648 ≤ x.toNat <;> by_cases h2 : 2147483648 ≤ y.toNat <;>
    by_cases h3 : 2147483648 ≤ (4294967296 - y.toNat + x.toNat) % 4294967296 <;>
    by_cases h4 : x.toNat < y.toNat <;>
    first
    | (exfalso; omega)
    | (simp only [h1, h2, h3, h4]; rfl)

/-- The condition "less" of x86 and the one of AArch64. The result `r` can have another form, for
example with a sum for the difference, so `simp` proves `h`. -/
@[machine_simp] theorem slt_x86 (x y r : W64) (h : r = x - y) :
    (BitVec.slt r 0#64 ^^ subOver x y r) = BitVec.slt x y := by rw [h, ← msb_slt, slt_flags]
@[machine_simp] theorem slt_arm (x y r : W64) (h : r = x - y) :
    (BitVec.slt r 0#64 == subOver x y r) = !BitVec.slt x y := by
  rw [← slt_x86 x y r h]
  cases BitVec.slt r 0#64 <;> cases subOver x y r <;> rfl

@[machine_simp] theorem slt_x8632 (x y r : W) (h : r = x - y) :
    (BitVec.slt r 0#32 ^^ subOver x y r) = BitVec.slt x y := by rw [h, ← msb_slt32, slt_flags32]
@[machine_simp] theorem slt_arm32 (x y r : W) (h : r = x - y) :
    (BitVec.slt r 0#32 == subOver x y r) = !BitVec.slt x y := by
  rw [← slt_x8632 x y r h]
  cases BitVec.slt r 0#32 <;> cases subOver x y r <;> rfl

/-- `cmn` compares with the negated operand. -/
theorem add_sub_over (x : W64) (n : Nat) (h : 0 < n) (h' : n < 9223372036854775808) (r : W64) :
    addOver x (BitVec.ofNat 64 n) r = subOver x (BitVec.ofNat 64 (18446744073709551616 - n)) r := by
  unfold addOver subOver
  rw [msb_nat (BitVec.ofNat 64 n), msb_nat (BitVec.ofNat 64 (18446744073709551616 - n)),
    BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, decide_eq_false (by omega), decide_eq_true (by omega)]
  cases x.msb <;> cases r.msb <;> rfl
@[machine_simp] theorem slt_x86_cmn (x r : W64) (n : Nat) (h : 0 < n) (h' : n < 9223372036854775808)
    (e : r = x + BitVec.ofNat 64 n) : (BitVec.slt r 0#64 ^^ addOver x (BitVec.ofNat 64 n) r) =
      BitVec.slt x (BitVec.ofNat 64 (18446744073709551616 - n)) := by
  rw [add_sub_over x n h h', slt_x86]
  rw [e]
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega
@[machine_simp] theorem slt_arm_cmn (x r : W64) (n : Nat) (h : 0 < n) (h' : n < 9223372036854775808)
    (e : r = x + BitVec.ofNat 64 n) : (BitVec.slt r 0#64 == addOver x (BitVec.ofNat 64 n) r) =
      !BitVec.slt x (BitVec.ofNat 64 (18446744073709551616 - n)) := by
  rw [← slt_x86_cmn x r n h h' e]
  cases BitVec.slt r 0#64 <;> cases addOver x (BitVec.ofNat 64 n) r <;> rfl

theorem add_sub_over32 (x : W) (n : Nat) (h : 0 < n) (h' : n < 2147483648) (r : W) :
    addOver x (BitVec.ofNat 32 n) r = subOver x (BitVec.ofNat 32 (4294967296 - n)) r := by
  unfold addOver subOver
  rw [msb_nat32 (BitVec.ofNat 32 n), msb_nat32 (BitVec.ofNat 32 (4294967296 - n)),
    BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, decide_eq_false (by omega), decide_eq_true (by omega)]
  cases x.msb <;> cases r.msb <;> rfl
@[machine_simp] theorem slt_x86_cmn32 (x r : W) (n : Nat) (h : 0 < n) (h' : n < 2147483648)
    (e : r = x + BitVec.ofNat 32 n) : (BitVec.slt r 0#32 ^^ addOver x (BitVec.ofNat 32 n) r) =
      BitVec.slt x (BitVec.ofNat 32 (4294967296 - n)) := by
  rw [add_sub_over32 x n h h', slt_x8632]
  rw [e]
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega
@[machine_simp] theorem slt_arm_cmn32 (x r : W) (n : Nat) (h : 0 < n) (h' : n < 2147483648)
    (e : r = x + BitVec.ofNat 32 n) : (BitVec.slt r 0#32 == addOver x (BitVec.ofNat 32 n) r) =
      !BitVec.slt x (BitVec.ofNat 32 (4294967296 - n)) := by
  rw [← slt_x86_cmn32 x r n h h' e]
  cases BitVec.slt r 0#32 <;> cases addOver x (BitVec.ofNat 32 n) r <;> rfl

theorem lit_slt (x : W64) (n : Nat) (h : n ≠ 9223372036854775808 - 1)
    (h' : n < 18446744073709551616) : BitVec.slt (BitVec.ofNat 64 n) x =
      !BitVec.slt x (BitVec.ofNat 64 ((n + 1) % 18446744073709551616)) := by
  have := x.isLt
  rw [BitVec.slt_eq_ult, BitVec.slt_eq_ult, ult_toNat, ult_toNat, msb_nat x, msb_nat, msb_nat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  by_cases a : 9223372036854775808 ≤ x.toNat <;>
    by_cases b : 9223372036854775808 ≤ n % 18446744073709551616 <;>
    by_cases c : 9223372036854775808 ≤ (n + 1) % 18446744073709551616 % 18446744073709551616 <;>
    by_cases d : n % 18446744073709551616 < x.toNat <;>
    by_cases e : x.toNat < (n + 1) % 18446744073709551616 % 18446744073709551616 <;>
    first
    | (exfalso; omega)
    | (simp only [a, b, c, d, e]; rfl)

theorem lit_slt32 (x : W) (n : Nat) (h : n ≠ 2147483648 - 1) (h' : n < 4294967296) :
    BitVec.slt (BitVec.ofNat 32 n) x = !BitVec.slt x (BitVec.ofNat 32 ((n + 1) % 4294967296)) := by
  have := x.isLt
  rw [BitVec.slt_eq_ult, BitVec.slt_eq_ult, ult_toNat, ult_toNat, msb_nat32 x, msb_nat32, msb_nat32,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  by_cases a : 2147483648 ≤ x.toNat <;> by_cases b : 2147483648 ≤ n % 4294967296 <;>
    by_cases c : 2147483648 ≤ (n + 1) % 4294967296 % 4294967296 <;>
    by_cases d : n % 4294967296 < x.toNat <;>
    by_cases e : x.toNat < (n + 1) % 4294967296 % 4294967296 <;>
    first
    | (exfalso; omega)
    | (simp only [a, b, c, d, e]; rfl)

/-- A mask from the sign selects. -/
@[machine_simp] theorem and_sign (x y : W64) :
    x &&& y.sshiftRight 63 = bif BitVec.slt y 0#64 then x else 0#64 := by
  rw [← msb_slt]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_sshiftRight]
  have t : (if 63 + i < 64 then y.getLsbD (63 + i) else y.msb) = y.msb := by
    split
    · rw [show 63 + i = 64 - 1 by omega, ← BitVec.msb_eq_getLsbD_last]
    · rfl
  rw [t]
  cases y.msb <;> simp [hi] <;> omega
@[machine_simp] theorem and_not_sign (x y : W64) :
    x &&& ~~~(y.sshiftRight 63) = bif BitVec.slt y 0#64 then 0#64 else x := by
  have e : x &&& ~~~(y.sshiftRight 63) = x ^^^ (x &&& y.sshiftRight 63) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true,
      Bool.true_and]
    cases x.getLsbD i <;> cases (y.sshiftRight 63).getLsbD i <;> rfl
  rw [e, and_sign]
  cases BitVec.slt y 0#64
  · exact BitVec.xor_zero
  · exact BitVec.xor_self
@[machine_simp] theorem sign_and (x y : W64) :
    y.sshiftRight 63 &&& x = bif BitVec.slt y 0#64 then x else 0#64 := by
  rw [BitVec.and_comm, and_sign]
@[machine_simp] theorem not_sign_and (x y : W64) :
    ~~~(y.sshiftRight 63) &&& x = bif BitVec.slt y 0#64 then 0#64 else x := by
  rw [BitVec.and_comm, and_not_sign]

/-- A mask from the sign selects. -/
@[machine_simp] theorem and_sign32 (x y : W) :
    x &&& y.sshiftRight 31 = bif BitVec.slt y 0#32 then x else 0#32 := by
  rw [← msb_slt32]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_sshiftRight]
  have t : (if 31 + i < 32 then y.getLsbD (31 + i) else y.msb) = y.msb := by
    split
    · rw [show 31 + i = 32 - 1 by omega, ← BitVec.msb_eq_getLsbD_last]
    · rfl
  rw [t]
  cases y.msb <;> simp [hi] <;> omega
@[machine_simp] theorem and_not_sign32 (x y : W) :
    x &&& ~~~(y.sshiftRight 31) = bif BitVec.slt y 0#32 then 0#32 else x := by
  have e : x &&& ~~~(y.sshiftRight 31) = x ^^^ (x &&& y.sshiftRight 31) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true,
      Bool.true_and]
    cases x.getLsbD i <;> cases (y.sshiftRight 31).getLsbD i <;> rfl
  rw [e, and_sign32]
  cases BitVec.slt y 0#32
  · exact BitVec.xor_zero
  · exact BitVec.xor_self
@[machine_simp] theorem sign_and32 (x y : W) :
    y.sshiftRight 31 &&& x = bif BitVec.slt y 0#32 then x else 0#32 := by
  rw [BitVec.and_comm, and_sign32]
@[machine_simp] theorem not_sign_and32 (x y : W) :
    ~~~(y.sshiftRight 31) &&& x = bif BitVec.slt y 0#32 then 0#32 else x := by
  rw [BitVec.and_comm, and_not_sign32]

/-! ### Selections -/

@[machine_simp] theorem cond_one_zero (p : Bool) : (bif p then 1#64 else 0#64) = bit64 p := rfl
@[machine_simp] theorem cond_zero_one (p : Bool) : (bif p then 0#64 else 1#64) = bit64 (!p) := by
  cases p <;> rfl
@[machine_simp] theorem cond_bit_zero (p q : Bool) :
    (bif p then bit64 q else 0#64) = bit64 (p && q) := by
  cases p <;> rfl
@[machine_simp] theorem cond_bit_one (p q : Bool) :
    (bif p then bit64 q else 1#64) = bit64 (!p || q) := by cases p <;> rfl
@[machine_simp] theorem cond_zero_bit (p q : Bool) :
    (bif p then 0#64 else bit64 q) = bit64 (!p && q) := by cases p <;> rfl
@[machine_simp] theorem cond_one_bit (p q : Bool) :
    (bif p then 1#64 else bit64 q) = bit64 (p || q) := by
  cases p <;> rfl
@[machine_simp] theorem cond_inc (p : Bool) (x : W64) :
    (bif p then x + 1#64 else x) = x + bit64 p := by
  cases p
  · exact (BitVec.add_zero x).symm
  · rfl
@[machine_simp] theorem cond_inc' (p : Bool) (x : W64) :
    (bif p then x else x + 1#64) = x + bit64 (!p) := by
  cases p
  · rfl
  · exact (BitVec.add_zero x).symm
@[machine_simp] theorem cond_dec (p : Bool) (x : W64) :
    (bif p then x - 1#64 else x) = x - bit64 p := by
  cases p
  · exact (BitVec.sub_zero x).symm
  · rfl
@[machine_simp] theorem cond_dec' (p : Bool) (x : W64) :
    (bif p then x else x - 1#64) = x - bit64 (!p) := by
  cases p
  · rfl
  · exact (BitVec.sub_zero x).symm

@[machine_simp] theorem cond_one_zero32 (p : Bool) : (bif p then 1#32 else 0#32) = bit p := rfl
@[machine_simp] theorem cond_zero_one32 (p : Bool) : (bif p then 0#32 else 1#32) = bit (!p) := by
  cases p <;> rfl
@[machine_simp] theorem cond_bit_zero32 (p q : Bool) :
    (bif p then bit q else 0#32) = bit (p && q) := by
  cases p <;> rfl
@[machine_simp] theorem cond_bit_one32 (p q : Bool) :
    (bif p then bit q else 1#32) = bit (!p || q) := by cases p <;> rfl
@[machine_simp] theorem cond_zero_bit32 (p q : Bool) :
    (bif p then 0#32 else bit q) = bit (!p && q) := by cases p <;> rfl
@[machine_simp] theorem cond_one_bit32 (p q : Bool) :
    (bif p then 1#32 else bit q) = bit (p || q) := by
  cases p <;> rfl
@[machine_simp] theorem cond_inc32 (p : Bool) (x : W) :
    (bif p then x + 1#32 else x) = x + bit p := by
  cases p
  · exact (BitVec.add_zero x).symm
  · rfl
@[machine_simp] theorem cond_inc'32 (p : Bool) (x : W) :
    (bif p then x else x + 1#32) = x + bit (!p) := by
  cases p
  · rfl
  · exact (BitVec.add_zero x).symm
@[machine_simp] theorem cond_dec32 (p : Bool) (x : W) :
    (bif p then x - 1#32 else x) = x - bit p := by
  cases p
  · exact (BitVec.sub_zero x).symm
  · rfl
@[machine_simp] theorem cond_dec'32 (p : Bool) (x : W) :
    (bif p then x else x - 1#32) = x - bit (!p) := by
  cases p
  · rfl
  · exact (BitVec.sub_zero x).symm

/-! ### Carries -/

/-- The carry out of `x + y + p` and the borrow of `x - y - p`. -/
def carryOut (x y : W64) (p : Bool) : Bool :=
  decide (18446744073709551616 ≤ x.toNat + y.toNat + p.toNat)
def borrowOut (x y : W64) (p : Bool) : Bool := decide (x.toNat < y.toNat + p.toNat)

theorem bit64_toNat (p : Bool) : (bit64 p).toNat = p.toNat := by cases p <;> rfl

@[machine_simp] theorem carry_bit (x y : W64) (p : Bool) :
    Tr.eval .carry x y (bit64 p) = bit64 (carryOut x y p) := by
  have := x.isLt
  have := y.isLt
  have := Bool.toNat_le p
  unfold Tr.eval carryOut
  dsimp only
  apply BitVec.eq_of_toNat_eq
  rw [bit64_toNat, bit64_toNat, BitVec.toNat_ofNat]
  by_cases h : 18446744073709551616 ≤ x.toNat + y.toNat + p.toNat
  · rw [decide_eq_true h, Bool.toNat_true]; omega
  · rw [decide_eq_false h, Bool.toNat_false]; omega
@[machine_simp] theorem carry_zero (x y : W64) :
    Tr.eval .carry x y 0#64 = bit64 (carryOut x y false) := carry_bit x y false
@[machine_simp] theorem carry_one (x y : W64) :
    Tr.eval .carry x y 1#64 = bit64 (carryOut x y true) := carry_bit x y true

@[machine_simp] theorem borrow_bit (x y : W64) (p : Bool) :
    Tr.eval .borrow x y (bit64 p) = bit64 (borrowOut x y p) := by
  unfold Tr.eval borrowOut
  dsimp only
  rw [bit64_toNat]
@[machine_simp] theorem borrow_zero (x y : W64) :
    Tr.eval .borrow x y 0#64 = bit64 (BitVec.ult x y) := borrow_bit x y false
@[machine_simp] theorem borrow_one (x y : W64) :
    Tr.eval .borrow x y 1#64 = bit64 (borrowOut x y true) := borrow_bit x y true

@[machine_simp] theorem borrowOut_false (x y : W64) : borrowOut x y false = BitVec.ult x y := rfl

theorem carryOut_comm (x y : W64) (p : Bool) : carryOut x y p = carryOut y x p := by
  unfold carryOut; rw [Nat.add_comm x.toNat]

theorem not_toNat (x : W64) : (~~~x).toNat = 18446744073709551615 - x.toNat := BitVec.toNat_not

/-- `adcs` with the complement is `sbcs`. -/
@[machine_simp] theorem carryOut_not (x y : W64) (p : Bool) :
    carryOut x (~~~y) p = !borrowOut x y (!p) := by
  have := y.isLt
  unfold carryOut borrowOut
  rw [not_toNat, ← decide_not]
  apply decide_eq_decide.mpr
  cases p <;> simp only [Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] <;> omega

@[machine_simp] theorem carryOut_lit (x : W64) (n : Nat) (h : 0 < n)
    (h' : n < 18446744073709551616) : carryOut x (BitVec.ofNat 64 n) false =
      !BitVec.ult x (BitVec.ofNat 64 (18446744073709551616 - n)) := by
  unfold carryOut
  rw [ult_toNat, ← decide_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Bool.toNat_false]
  exact decide_eq_decide.mpr (by omega)

@[machine_simp] theorem carryOut_big (x : W64) (n : Nat) (p : Bool) (h : 9223372036854775808 ≤ n)
    (h' : n < 18446744073709551616) : carryOut x (BitVec.ofNat 64 n) p =
      !borrowOut x (BitVec.ofNat 64 (18446744073709551615 - n)) (!p) := by
  rw [← carryOut_not]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [not_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

@[machine_simp] theorem carryOut_zero (x : W64) : carryOut x 0#64 false = false := by
  have := x.isLt
  exact decide_eq_false (by simp only [BitVec.toNat_ofNat, Bool.toNat_false]; omega)

@[machine_simp] theorem borrowOut_lit (x : W64) (n : Nat) (h : n < 18446744073709551615) :
    borrowOut x (BitVec.ofNat 64 n) true = BitVec.ult x (BitVec.ofNat 64 (n + 1)) := by
  unfold borrowOut
  rw [ult_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Bool.toNat_true]
  exact decide_eq_decide.mpr (by omega)

@[machine_simp] theorem borrowOut_zero (x : W64) (p : Bool) :
    borrowOut x 0#64 p = (x == 0#64 && p) := by
  cases p
  · rw [borrowOut_false, ult_zero, Bool.and_false]
  · rw [borrowOut_lit x 0 (by decide), ult_one, Bool.and_true]

/-- `sbc` and `adc` with a complement. -/
@[machine_simp] theorem add_not_bit (x y : W64) (p : Bool) :
    x + ~~~y + bit64 p = x - y - bit64 (!p) := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  have := Bool.toNat_le p
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub, not_toNat,
    bit64_toNat, bit64_toNat]
  cases p <;> simp only [Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] <;> omega

@[machine_simp] theorem sub_one_bit (x : W64) (p : Bool) : x - 1#64 + bit64 p = x - bit64 (!p) := by
  cases p
  · exact BitVec.add_zero _
  · exact (BitVec.sub_add_cancel x 1#64).trans (BitVec.sub_zero x).symm
@[machine_simp] theorem sub_one_bit32 (x : W) (p : Bool) : x - 1#32 + bit p = x - bit (!p) := by
  cases p
  · exact BitVec.add_zero _
  · exact (BitVec.sub_add_cancel x 1#32).trans (BitVec.sub_zero x).symm
@[machine_simp] theorem sum_ult_left (x y : W64) : BitVec.ult (x + y) x = carryOut x y false := by
  have := x.isLt
  have := y.isLt
  unfold carryOut
  rw [ult_toNat, BitVec.toNat_add, Bool.toNat_false]
  exact decide_eq_decide.mpr (by omega)
@[machine_simp] theorem sum_ult_right (x y : W64) : BitVec.ult (x + y) y = carryOut x y false := by
  rw [BitVec.add_comm, sum_ult_left, carryOut_comm]

/-! ### Amounts of shifts -/

@[machine_simp] theorem amount_and31 (a : W) : (a &&& 31#32).toNat % 32 = a.toNat % 32 := by
  rw [BitVec.toNat_and, show (31#32).toNat = 2^5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_mod ..
@[machine_simp] theorem amount_lo128 (x : W64) : (lo x).toNat % 128 = x.toNat % 128 := by
  rw [lo_toNat]; omega
@[machine_simp] theorem amount_not (x : W64) : (~~~x).toNat % 64 = 63 - x.toNat % 64 := by
  have := x.isLt
  rw [not_toNat]; omega
@[machine_simp] theorem amount_not32 (a : W) : (~~~a).toNat % 64 = 63 - a.toNat % 64 := by
  have := a.isLt
  rw [BitVec.toNat_not]; omega
@[machine_simp] theorem amount_rest (x : W64) : (63#64 - x).toNat % 64 = 63 - x.toNat % 64 := by
  have := x.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
@[machine_simp] theorem amount_rest32 (a : W) : (63#32 - a).toNat % 64 = 63 - a.toNat % 64 := by
  have := a.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
/-- The complement of a difference of an amount and a constant. -/
@[machine_simp] theorem amount_flip (x : W64) (n m : Nat) (h : m = n + 1) :
    ((x - BitVec.ofNat 64 m).toNat % 64 = 63 - (BitVec.ofNat 64 n - x).toNat % 64) = True := by
  have := x.isLt
  subst h
  apply eq_true
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega
@[machine_simp] theorem amount_flip' (x : W64) (n m : Nat) (h : m = n + 1) :
    ((BitVec.ofNat 64 n - x).toNat % 64 = 63 - (x - BitVec.ofNat 64 m).toNat % 64) = True := by
  have := x.isLt
  subst h
  apply eq_true
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega
/-- The complement of a difference of an amount and a constant. -/
@[machine_simp] theorem amount_flip32 (x : W) (n m : Nat) (h : m = n + 1) :
    ((x - BitVec.ofNat 32 m).toNat % 64 = 63 - (BitVec.ofNat 32 n - x).toNat % 64) = True := by
  have := x.isLt
  subst h
  apply eq_true
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega
@[machine_simp] theorem amount_flip'32 (x : W) (n m : Nat) (h : m = n + 1) :
    ((BitVec.ofNat 32 n - x).toNat % 64 = 63 - (x - BitVec.ofNat 32 m).toNat % 64) = True := by
  have := x.isLt
  subst h
  apply eq_true
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega
@[machine_simp] theorem amount_mod (n : Nat) : 63 - n % 64 % 64 = 63 - n % 64 := by omega

/-- An amount modulo 128 that is computed with 32 bits. -/
@[machine_simp] theorem amount_sub128 (x : W64) (n : Nat) :
    (lo x - BitVec.ofNat 32 n).toNat % 128 = (x - BitVec.ofNat 64 n).toNat % 128 := by
  have := x.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_sub, lo_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The bit 64 of an amount below 128 says that it is at least 64. -/
@[machine_simp] theorem amount_high (x : W64) :
    (x &&& 64#64 == 0#64) = decide (x.toNat % 128 < 64) := by
  have b : x.getLsbD 6 = decide (x.toNat / 2^6 % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  have e : x &&& 64#64 = 0#64 ↔ x.getLsbD 6 = false := by
    constructor
    · intro h
      have := congrArg (·.getLsbD 6) h
      simpa using this
    · intro h
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_and, show (64#64) = BitVec.twoPow 64 6 from rfl, BitVec.getLsbD_twoPow]
      by_cases g : 6 = i
      · subst g; rw [h]; rfl
      · simp [g]
  rw [Bool.eq_iff_iff, beq_iff_eq, e, b, decide_eq_false_iff_not, decide_eq_true_iff]
  omega
@[machine_simp] theorem amount_high32 (a : W) :
    (a &&& 64#32 == 0#32) = decide (a.toNat % 128 < 64) := by
  rw [← up_beq_lit _ 0 (by decide), ← up_and_lit, amount_high, toNat_up]

/-! ### Products and quotients with constants -/

@[machine_simp] theorem fold_udiv {w : Nat} (x y : BitVec w) : udiv x y = x / y := rfl
@[machine_simp] theorem fold_urem {w : Nat} (x y : BitVec w) : urem x y = x % y := rfl

theorem magic (x : W64) (M d k : Nat) (hd : 0 < d) (hM : M < 2^64) (hd' : d < 2^64)
    (lo : 2^(64+k) ≤ M * d) (hi : M * d ≤ 2^(64+k) + 2^k) :
    mulhu x (BitVec.ofNat 64 M) >>> k = x / BitVec.ofNat 64 d := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have mu : (mulhu x (BitVec.ofNat 64 M)).toNat = x.toNat * M / 2^64 := by
    have := Nat.mul_lt_mul'' hx hM
    unfold mulhu
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hM]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, mu, Nat.div_div_eq_div_mul,
    ← Nat.pow_add, BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd']
  generalize x.toNat = n at *
  have p : 0 < 2^(64+k) := Nat.pow_pos (by decide)
  have q := Nat.div_add_mod n d
  have r := Nat.mod_lt n hd
  apply Nat.div_eq_of_lt_le
  · -- `n / d * 2^(64+k) ≤ n * M`
    apply Nat.le_of_mul_le_mul_right (c := d) _ hd
    calc n / d * 2^(64+k) * d = (d * (n / d)) * 2^(64+k) := by
          rw [Nat.mul_right_comm, Nat.mul_comm (n / d) d]
      _ ≤ n * 2^(64+k) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ n * (M * d) := Nat.mul_le_mul_left _ lo
      _ = n * M * d := (Nat.mul_assoc ..).symm
  · apply Nat.lt_of_mul_lt_mul_right (a := d)
    have kk : 2^(64+k) = 2^64 * 2^k := Nat.pow_add ..
    have s : n * 2^k < 2^(64+k) := by
      rw [kk]; exact Nat.mul_lt_mul_of_pos_right hx (Nat.pow_pos (by decide))
    calc n * M * d = n * (M * d) := Nat.mul_assoc ..
      _ ≤ n * (2^(64+k) + 2^k) := Nat.mul_le_mul_left _ hi
      _ = n * 2^(64+k) + n * 2^k := Nat.mul_add ..
      _ < n * 2^(64+k) + 2^(64+k) := Nat.add_lt_add_left s _
      _ = (n + 1) * 2^(64+k) := (Nat.succ_mul ..).symm
      _ ≤ (d * (n / d + 1)) * 2^(64+k) := Nat.mul_le_mul_right _ (by rw [Nat.mul_add]; omega)
      _ = (n / d + 1) * 2^(64+k) * d := by rw [Nat.mul_comm d, Nat.mul_right_comm]

@[machine_simp] theorem div3 (x : W64) : mulhu x 0xaaaaaaaaaaaaaaab#64 >>> 1 = x / 3#64 :=
  magic x _ 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)
@[machine_simp] theorem div3' (x : W64) : mulhu 0xaaaaaaaaaaaaaaab#64 x >>> 1 = x / 3#64 := by
  rw [← div3]; unfold mulhu; rw [Nat.mul_comm]

@[machine_simp] theorem div40 (a : W) : (up a * 0xcccccccd#64) >>> 37 = up (a / 40#32) := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_mul, toNat_up, toNat_up,
    BitVec.toNat_udiv]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega
@[machine_simp] theorem div40' (a : W) : (0xcccccccd#64 * up a) >>> 37 = up (a / 40#32) := by
  rw [BitVec.mul_comm, div40]

end AsIf.Machine
