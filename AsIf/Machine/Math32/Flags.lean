import AsIf.Machine.Glue

/-!
Comparisons of binary32 numbers. The condition codes of both machines after a comparison become one
of `flt`, `fle` and `feq`, or their negation, also when a number is a NaN.
-/

namespace AsIf.Machine

open AsIf.MathCore Grid EFT EFT.Lane

/-- The place of a number among all numbers, and 0 for a NaN. -/
def rank (a : W) : Nat := Ordered.word F a.toNat

theorem flt_rank (a b : W) : flt a b = decide (0 < rank a ∧ rank a < rank b) := rfl
theorem fle_rank (a b : W) : fle a b = decide (0 < rank a ∧ rank a ≤ rank b) := rfl
theorem feq_rank (a b : W) : feq a b = decide (0 < rank a ∧ rank a = rank b) := rfl

theorem isNaN32_rank (a : W) : isNaN32 a = decide (rank a = 0) := by
  cases h : isNaN32 a with
  | true => exact (decide_eq_true (Ordered.word_nan (of_decide_eq_true h))).symm
  | false =>
    have n : ¬ 0x7f800000 < a.toNat % 2^31 := of_decide_eq_false h
    have lt := a.isLt
    have e := Ordered.word_of_nonnan F (d := a.toNat) (by change a.toNat < 2 * 2^31; omega)
      (by change a.toNat % 2^31 ≤ 0x7f800000; omega)
    refine (decide_eq_false ?_).symm
    unfold rank
    rw [e]
    unfold Ordered.signed Ordered.zero
    change ¬ (if decide (2^31 ≤ a.toNat) = true then 0x7f800000 + 1 - a.toNat % 2^31
      else 0x7f800000 + 1 + a.toNat % 2^31) = 0
    split <;> omega

/-- For the rules below: compare the places. -/
macro "by_rank" : tactic => `(tactic| (
  simp only [flt_rank, fle_rank, feq_rank, isNaN32_rank]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, beq_iff_eq, ← Bool.decide_or, decide_eq_decide]
  omega))

variable (a b : W)

/-! ### x86-64 after `ucomiss` -/

/-- Below or equal, or no order. -/
@[machine_simp ↓] theorem flags_not_above : (!fle a b || !(flt b a || flt a b)) = !flt a b := by
  by_rank
@[machine_simp ↓] theorem flags_not_above' : (!fle a b || !(flt a b || flt b a)) = !flt a b := by
  by_rank
@[machine_simp ↓] theorem flags_above : (fle a b && (flt b a || flt a b)) = flt a b := by by_rank
@[machine_simp ↓] theorem flags_above' : (fle a b && (flt a b || flt b a)) = flt a b := by by_rank

/-- Equal, from the flags for "equal, or no order" and for "no order". -/
@[machine_simp ↓] theorem flags_equal :
    (!(flt b a || flt a b) && !(isNaN32 a || isNaN32 b)) = feq a b := by by_rank
@[machine_simp ↓] theorem flags_equal' :
    (!(isNaN32 a || isNaN32 b) && !(flt b a || flt a b)) = feq a b := by by_rank
@[machine_simp ↓] theorem flags_differ :
    ((flt b a || flt a b) || (isNaN32 a || isNaN32 b)) = !feq a b := by by_rank
@[machine_simp ↓] theorem flags_differ' :
    ((isNaN32 a || isNaN32 b) || (flt b a || flt a b)) = !feq a b := by by_rank

/-! ### AArch64 after `fcmp` -/

/-- Greater or equal. -/
@[machine_simp ↓] theorem flags_ge : (flt a b == (isNaN32 a || isNaN32 b)) = fle b a := by by_rank
@[machine_simp ↓] theorem flags_gt :
    (!feq a b && flt a b == (isNaN32 a || isNaN32 b)) = flt b a := by by_rank
/-- Greater, or no order. -/
@[machine_simp ↓] theorem flags_hi : (!flt a b && !feq a b) = !fle a b := by by_rank
@[machine_simp ↓] theorem flags_ls : (flt a b || feq a b) = fle a b := by by_rank

/-! ### AArch64 after `cmn`, a comparison with a negative constant -/

theorem slt_zero (x : W) : BitVec.slt x 0#32 = x.msb := by
  rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, BitVec.msb_eq_decide, decide_eq_true_eq,
    BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  change _ < (0 : Int) ↔ _
  split <;> omega

/-- Greater or equal. -/
@[machine_simp ↓] theorem flags_cmn_ge (x : W) (c : Nat) (h : 0 < c ∧ c < 2147483648) :
    (BitVec.slt (x + BitVec.ofNat 32 c) 0#32 == BitVec.slt ((x ^^^ x + BitVec.ofNat 32 c) &&&
      (x + BitVec.ofNat 32 c ^^^ BitVec.ofNat 32 c)) 0#32) =
      BitVec.sle (BitVec.ofNat 32 (4294967296 - c)) x := by
  have lt := x.isLt
  have e : (BitVec.ofNat 32 c).toNat = c := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e' : (BitVec.ofNat 32 (4294967296 - c)).toNat = 4294967296 - c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have key : BitVec.sle (BitVec.ofNat 32 (4294967296 - c)) x =
      decide (x.toNat < 2^31 ∨ 4294967296 - c ≤ x.toNat) := by
    rw [Bool.eq_iff_iff, BitVec.sle_iff_toInt_le, BitVec.toInt_eq_toNat_cond,
      BitVec.toInt_eq_toNat_cond, e', decide_eq_true_eq]
    split <;> split <;> omega
  rw [key, slt_zero, slt_zero, BitVec.msb_and, BitVec.msb_xor, BitVec.msb_xor, BitVec.msb_eq_decide,
    BitVec.msb_eq_decide, BitVec.msb_eq_decide, BitVec.toNat_add, e]
  rw [show decide (2^(32-1) ≤ c) = false from decide_eq_false (by omega)]
  by_cases a : x.toNat < 2^31
  · rw [show decide (2^(32-1) ≤ x.toNat) = false from decide_eq_false (by omega),
      decide_eq_true (Or.inl a)]
    generalize decide (2^(32-1) ≤ (x.toNat + c) % 2^32) = p
    cases p <;> rfl
  · rw [show decide (2^(32-1) ≤ x.toNat) = true from decide_eq_true (by omega)]
    by_cases b : x.toNat + c < 2^32
    · rw [show decide (2^(32-1) ≤ (x.toNat + c) % 2^32) = true from decide_eq_true (by omega),
        show decide (x.toNat < 2^31 ∨ 4294967296 - c ≤ x.toNat) = false from decide_eq_false
          (by omega)]
      rfl
    · rw [show decide (2^(32-1) ≤ (x.toNat + c) % 2^32) = false from decide_eq_false (by omega),
        show decide (x.toNat < 2^31 ∨ 4294967296 - c ≤ x.toNat) = true from decide_eq_true
          (by omega)]
      rfl

/-- In the order of the operands that `Source.lean` has. -/
theorem fle_of_flt (h : flt a b = true) : fle a b = true := by
  rw [flt_rank, decide_eq_true_eq] at h
  rw [fle_rank, decide_eq_true_eq]
  omega

end AsIf.Machine
