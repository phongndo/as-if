import AsIfReal.Nearest
import AsIf.MathCore.Source

/-!
What a function of one binary32 word has to return, for all words, and the facts about words and
real numbers that `Spec32.lean` needs. `real x` is the real number of a finite word.
-/

namespace AsIfReal.Machine
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid

set_option maxRecDepth 10000

/-- `A` is the result for `+inf`, `B` for `-inf`, and `R x y` says that `y` is right for the finite
word `x`. -/
structure Spec32 where
  A : W
  B : W
  R : W → W → Prop

namespace Spec32

abbrev nan : W := 0x7fc00000#32
abbrev inf : W := 0x7f800000#32
abbrev minf : W := 0xff800000#32
abbrev one : W := 0x3f800000#32
abbrev mone : W := 0xbf800000#32
abbrev NaN (x : W) : Prop := 0x7f800000 < x.toNat % 2^31

/-- `y` is right for the word `x`. A NaN gives a NaN, whose sign and payload are left open. -/
def Right (S : Spec32) (x y : W) : Prop :=
  if NaN x then NaN y else if x = inf then y = S.A else if x = minf then y = S.B
  else finite x ∧ S.R x y

/-- The function `f` is right for all words. -/
def Holds (S : Spec32) (f : W → W) : Prop := ∀ x, S.Right x (f x)

theorem holds {S : Spec32} {f : W → W} (n : ∀ x, NaN x → NaN (f x)) (a : f inf = S.A)
    (b : f minf = S.B) (r : ∀ x, finite x → S.R x (f x)) : S.Holds f := by
  intro x
  unfold Right
  split_ifs with h i j
  · exact n x h
  · rw [i, a]
  · rw [j, b]
  · have fx : finite x := by
      have i : x.toNat ≠ 0x7f800000 := fun e => i (BitVec.eq_of_toNat_eq e)
      have j : x.toNat ≠ 0xff800000 := fun e => j (BitVec.eq_of_toNat_eq e)
      have := x.isLt
      show x.toNat % 2^31 < 0x7f800000
      omega
    exact ⟨fx, r x fx⟩

/-! ## Words and real numbers -/

theorem real_abs (x : W) : |real x| = (value F.n (x.toNat % 2^31) : ℝ)/2^149 := by
  unfold real
  rw [val_signed, abs_div, abs_of_pos (show (0:ℝ) < 2^149 by positivity)]
  split_ifs
  · rw [Int.cast_neg, abs_neg, Int.cast_natCast, Nat.abs_cast]
  · rw [Int.cast_natCast, Nat.abs_cast]

theorem real_plus {c : W} (h : c.toNat < 2^31) : real c = (value F.n c.toNat : ℝ)/2^149 := by
  unfold real
  rw [val_signed, ite_eq_right (by omega), Nat.mod_eq_of_lt h, Int.cast_natCast]

theorem value_lt {i j : ℕ} : value F.n i < value F.n j ↔ i < j := by
  rw [← not_le, ← not_le, value_le]

theorem abs_lt_word {x c : W} (h : c.toNat < 2^31) :
    |real x| < real c ↔ x.toNat % 2^31 < c.toNat := by
  rw [real_abs, real_plus h, div_lt_div_iff_of_pos_right (by positivity), Nat.cast_lt, value_lt]

theorem word_lt_abs {x c : W} (h : c.toNat < 2^31) :
    real c < |real x| ↔ c.toNat < x.toNat % 2^31 := by
  rw [real_abs, real_plus h, div_lt_div_iff_of_pos_right (by positivity), Nat.cast_lt, value_lt]

theorem real_zero : real 0#32 = 0 := by
  unfold real; rw [show val 0#32 = 0 by decide +kernel]; simp

theorem zero_iff {x : W} : real x = 0 ↔ x = 0#32 ∨ x = 0x80000000#32 := by
  have := @word_lt_abs x 0#32 (by decide)
  rw [real_zero, abs_pos] at this
  have l := x.isLt
  rw [← not_iff_not, ← ne_eq, this, ← BitVec.toNat_inj, ← BitVec.toNat_inj]
  show 0 < _ ↔ ¬ (x.toNat = 0 ∨ x.toNat = 0x80000000)
  omega

theorem sign (x : W) : (x.toNat < 2^31 → 0 ≤ real x) ∧ (2^31 ≤ x.toNat → real x ≤ 0) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [real_plus h]; positivity
  · unfold real
    rw [val_signed, ite_eq_left h, Int.cast_neg, neg_div]
    simp only [Int.cast_natCast, Left.neg_nonpos_iff]
    positivity

/-- A comparison with the number of a word `c ≥ 0`, and with its negative, in terms of the words. -/
theorem plus {x c : W} {v : ℝ} (hc : real c = v) (h : 0 < c.toNat ∧ c.toNat < 2^31) :
    (real x < v ↔ x.toNat < c.toNat ∨ 2^31 ≤ x.toNat) ∧
      (v < real x ↔ c.toNat < x.toNat ∧ x.toNat < 2^31) := by
  have a := @abs_lt_word x c h.2
  have b := @word_lt_abs x c h.2
  have s := sign x
  have p : 0 < real c := by
    have := (@word_lt_abs c 0#32 (by decide)).mpr (by rw [Nat.mod_eq_of_lt h.2]; exact h.1)
    rw [real_zero] at this
    exact lt_of_le_of_ne ((sign c).1 h.2) (Ne.symm (abs_pos.mp this))
  have l := x.isLt
  subst hc
  by_cases m : x.toNat < 2^31
  · rw [abs_of_nonneg (s.1 m), Nat.mod_eq_of_lt m] at a b
    rw [a, b]; omega
  · have := s.2 (by omega)
    constructor
    · exact ⟨fun _ => by omega, fun _ => by linarith⟩
    · exact ⟨fun _ => by linarith, fun _ => by omega⟩

theorem minus {x c : W} {v : ℝ} (hc : real c = v) (h : 0 < c.toNat ∧ c.toNat < 2^31) :
    (real x < -v ↔ 2^31 + c.toNat < x.toNat) ∧
      (-v < real x ↔ x.toNat < 2^31 + c.toNat) := by
  have a := @abs_lt_word x c h.2
  have b := @word_lt_abs x c h.2
  have s := sign x
  have p : 0 < real c := by
    have := (@plus c 0x00000001#32 _ rfl (by decide)).2
    rcases Nat.lt_or_ge 1 c.toNat with q | q
    · exact lt_of_le_of_lt ((sign 1#32).1 (by decide)) (this.mpr ⟨q, h.2⟩)
    · rw [show c = 1#32 from BitVec.eq_of_toNat_eq (by show c.toNat = 1; omega)]
      unfold real
      rw [show val 1#32 = 1 by decide +kernel]
      positivity
  have l := x.isLt
  subst hc
  by_cases m : x.toNat < 2^31
  · have := s.1 m
    constructor
    · exact ⟨fun _ => by linarith, fun _ => by omega⟩
    · exact ⟨fun _ => by omega, fun _ => by linarith⟩
  · have := s.2 (by omega)
    rw [abs_of_nonpos this] at a b
    rw [lt_neg, neg_lt, a, b]; omega

theorem real_one : real one = 1 := by
  unfold real; rw [show val one = 2^149 by decide +kernel]; norm_num

theorem real_two : real 0x40000000#32 = 2 := by
  unfold real; rw [show val 0x40000000#32 = 2^150 by decide +kernel]; norm_num

theorem real_half : real 0x3f000000#32 = 1/2 := by
  unfold real; rw [show val 0x3f000000#32 = 2^148 by decide +kernel]; norm_num

/-! The words of the points and ranges where a function has no real value. -/

theorem one_word {x : W} (h : real x = 1) : x = one := by
  have a := @plus x one 1 real_one (by decide)
  have o : one.toNat = 0x3f800000 := rfl
  have l : ¬ real x < 1 := by rw [h]; exact lt_irrefl _
  have g : ¬ 1 < real x := by rw [h]; exact lt_irrefl _
  rw [a.1] at l
  rw [a.2] at g
  apply BitVec.eq_of_toNat_eq
  omega

theorem mone_word {x : W} (h : real x = -1) : x = mone := by
  have a := @minus x one 1 real_one (by decide)
  have o : one.toNat = 0x3f800000 := rfl
  have m : mone.toNat = 0xbf800000 := rfl
  have l : ¬ real x < -1 := by rw [h]; exact lt_irrefl _
  have g : ¬ -1 < real x := by rw [h]; exact lt_irrefl _
  rw [a.1] at l
  rw [a.2] at g
  apply BitVec.eq_of_toNat_eq
  omega

theorem two_word {x : W} (h : real x = 2) : x = 0x40000000#32 := by
  have a := @plus x 0x40000000#32 2 real_two (by decide)
  have o : (0x40000000#32 : W).toNat = 0x40000000 := rfl
  have l : ¬ real x < 2 := by rw [h]; exact lt_irrefl _
  have g : ¬ 2 < real x := by rw [h]; exact lt_irrefl _
  rw [a.1] at l
  rw [a.2] at g
  apply BitVec.eq_of_toNat_eq
  omega

theorem half_word {x : W} (h : real x = 1/2) : x = 0x3f000000#32 := by
  have a := @plus x 0x3f000000#32 (1/2) real_half (by decide)
  have o : (0x3f000000#32 : W).toNat = 0x3f000000 := rfl
  have l : ¬ real x < 1/2 := by rw [h]; exact lt_irrefl _
  have g : ¬ 1/2 < real x := by rw [h]; exact lt_irrefl _
  rw [a.1] at l
  rw [a.2] at g
  apply BitVec.eq_of_toNat_eq
  omega

theorem neg_word {x : W} (fx : finite x) (h : real x < 0) :
    0x80000000 < x.toNat ∧ x.toNat ≤ 0xff800000 := by
  have f : x.toNat % 2^31 < 0x7f800000 := fx
  have l := x.isLt
  have a : 2^31 ≤ x.toNat := by
    by_contra n
    exact absurd ((sign x).1 (by omega)) (not_le.mpr h)
  have b : x.toNat ≠ 0x80000000 := fun e =>
    h.ne (zero_iff.mpr (Or.inr (BitVec.eq_of_toNat_eq e)))
  omega

theorem above_one {x : W} (fx : finite x) (h : 1 < real x) :
    0x3f800000 < x.toNat ∧ x.toNat ≤ 0x7f800000 := by
  have f : x.toNat % 2^31 < 0x7f800000 := fx
  have a := (@plus x one 1 real_one (by decide)).2.mp h
  have o : one.toNat = 0x3f800000 := rfl
  omega

theorem above_two {x : W} (fx : finite x) (h : 2 < real x) :
    0x40000000 < x.toNat ∧ x.toNat ≤ 0x7f800000 := by
  have f : x.toNat % 2^31 < 0x7f800000 := fx
  have a := (@plus x 0x40000000#32 2 real_two (by decide)).2.mp h
  have o : (0x40000000#32 : W).toNat = 0x40000000 := rfl
  omega

theorem below_mone {x : W} (fx : finite x) (h : real x < -1) :
    0xbf800000 < x.toNat ∧ x.toNat ≤ 0xff800000 := by
  have f : x.toNat % 2^31 < 0x7f800000 := fx
  have l := x.isLt
  have a := (@minus x one 1 real_one (by decide)).1.mp h
  have o : one.toNat = 0x3f800000 := rfl
  omega

theorem abs_above {x : W} (fx : finite x) (h : 1 < |real x|) :
    0x3f800000 < x.toNat % 2^31 ∧ x.toNat % 2^31 ≤ 0x7f800000 := by
  have f : x.toNat % 2^31 < 0x7f800000 := fx
  have a := (@word_lt_abs x one (by decide)).mp (by rw [real_one]; exact h)
  have o : one.toNat = 0x3f800000 := rfl
  omega

end Spec32

end AsIfReal.Machine
