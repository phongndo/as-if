import AsIf.Machine.ArithWord
import AsIf.Machine.Math64.Bisect

/-!
What the PTX proofs of the reciprocal square root and of `hypot` share: one step of the searches, a
shift by a word, and a comparison of two words.
-/

namespace AsIf.GPU.PTX64.Machine64.Bisect

open AsIf.Math64 AsIf.Machine AsIf.Machine.Bisect

variable {p : W64 → Bool} {y b n y' : W64}

theorem minus_one (n : W64) : n - 1#64 = n + 0xffffffffffffffff#64 := BitVec.sub_eq_add_neg n 1#64

/-- The last step gives the result of the search. -/
theorem last (i : Going p y b n) (h : (n == 1#64) = true)
    (e : y' = cond (p (y + b)) (y + b) y) : y' = (search p 54).1 :=
  (going_last i (by rw [eq_of_beq h]; decide) e).symm

/-- Every other step gives the invariant and a smaller counter. -/
theorem step (i : Going p y b n) (h : (n == 1#64) = false)
    (e : y' = cond (p (y + b)) (y + b) y) :
    Going p y' (b >>> 1) (n - 1#64) ∧ (n - 1#64).toNat < n.toNat := by
  rw [minus_one]
  refine ⟨going_step i (fun z => ?_) e, going_less i⟩
  rw [← minus_one] at z
  rw [BitVec.sub_eq_iff_eq_add.mp z, BitVec.zero_add] at h
  exact absurd h (by decide)

/-- A shift that is less than the width, with a count of 64 bits. -/
theorem shl_word {a s : W64} (h : s.toNat < 64) :
    (bif BitVec.ult s 64#64 then a <<< (s.toNat % 64) else 0#64) = a <<< s.toNat := by
  rw [show BitVec.ult s 64#64 = true from decide_eq_true h, Bool.cond_true, Nat.mod_eq_of_lt h]

/-- `a` is less than `b` in the upper words, or they are equal and it is less in the lower ones. -/
theorem below_words (a b : W64) (c : Bool) :
    ((a == b && c) || BitVec.ult a b) = borrowOut a b c := by
  have e : (a == b) = decide (a.toNat = b.toNat) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.toNat_inj]
  refine Bool.eq_iff_iff.mpr ?_
  rw [e]
  unfold borrowOut BitVec.ult
  cases c <;>
    simp only [Bool.and_false, Bool.and_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_iff,
      Bool.toNat_true, Bool.toNat_false] <;> omega

end AsIf.GPU.PTX64.Machine64.Bisect
