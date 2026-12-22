import AsIf.MathCore.C

/-!
Fields of a binary32 word. The C code takes a word apart with masks and shifts. These
lemmas state the same steps as division and remainder of natural numbers.
-/

namespace AsIf.MathCore

theorem toNat_small {n : Nat} (h : n < 2^32) : (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem and_low (x : W) {k : Nat} {m : W} (hm : m.toNat = 2^k-1) :
    (x &&& m).toNat = x.toNat % 2^k := by
  rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]

theorem mag_eq (x : W) : (x &&& 0x7fffffff#32).toNat = x.toNat % 2^31 :=
  and_low x (k := 31) rfl

theorem frac_eq (x : W) : (x &&& 0x7fffff#32).toNat = x.toNat % 2^23 :=
  and_low x (k := 23) rfl

theorem sign_eq (x : W) : (x &&& 0x80000000#32).toNat = x.toNat / 2^31 * 2^31 := by
  have lt := x.isLt
  rw [BitVec.toNat_and, show (0x80000000#32).toNat = 2^31 from rfl]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow]
  rcases Nat.lt_trichotomy i 31 with h | rfl | h
  · simp [show ¬ 31 ≤ i by omega, show 31 ≠ i by omega]
  · simp
  · rw [show i-31+31 = i by omega, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt
      (Nat.pow_le_pow_right (by decide) (show 32 ≤ i by omega)))]
    simp

/-- Fields that do not overlap can be joined with `|||` or added. -/
theorem or_eq_add {x y : W} {k : Nat} (hx : x.toNat < 2^k) (hy : y.toNat % 2^k = 0) :
    (y ||| x).toNat = y.toNat + x.toNat := by
  obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hy
  rw [BitVec.toNat_or, hc, ← Nat.two_pow_add_eq_or_of_lt hx]

theorem clz_eq (x : W) : (clz x).toNat = 31 - x.toNat.log2 := by
  unfold clz
  rw [BitVec.toNat_ofNat]
  omega

/-! `simp` proves `Bool.cond_true` by computation, and the kernel then evaluates the other
conditions of a C function to compare them. These versions are cited as equations. -/

theorem cond_t {α : Type} (a b : α) : cond true a b = a := id rfl
theorem cond_f {α : Type} (a b : α) : cond false a b = b := id rfl
theorem or_f (a : Bool) : (false || a) = a := by cases a <;> rfl

end AsIf.MathCore
