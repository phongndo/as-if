import AsIf.MathCore.Compare
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Correct rounding of a positive real number to binary32. -/

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid

set_option maxRecDepth 10000

/-- The midpoint between the words `i` and `i+1`, as a real number. For the largest finite word
it is the midpoint with `2^128`. -/
noncomputable def cut (i : ℕ) : ℝ := (mid i : ℝ) / 2^150

/-- **IEEE-754 rounding to nearest, ties to even**, for a positive real `v` and a word `y`
without a sign bit. The infinite word is `0x7f800000`. A word `i` is below the result when `v`
is above the midpoint that follows `i`, or equal to it when `i` is odd. -/
def Nearest (v : ℝ) (y : BitVec 32) : Prop := y.toNat ≤ 0x7f800000 ∧
  ∀ i < 0x7f800000, i < y.toNat ↔ cut i < v ∨ (cut i = v ∧ i % 2 = 1)

/-- The definition selects one word. -/
theorem Nearest.unique {v : ℝ} {y z : BitVec 32} (hy : Nearest v y) (hz : Nearest v z) : y = z := by
  apply BitVec.eq_of_toNat_eq
  rcases Nat.lt_trichotomy y.toNat z.toNat with h | h | h
  · have h1 := (hz.2 y.toNat (by have := hz.1; omega)).mp h
    exact absurd ((hy.2 y.toNat (by have := hz.1; omega)).mpr h1) (Nat.lt_irrefl _)
  · exact h
  · have h1 := (hy.2 z.toNat (by have := hy.1; omega)).mp h
    exact absurd ((hz.2 z.toNat (by have := hy.1; omega)).mpr h1) (Nat.lt_irrefl _)

/-- The value of a finite word. -/
noncomputable def real (w : BitVec 32) : ℝ := (val w : ℝ) / 2^149

theorem real_word {i : ℕ} (h : i < 2^31) : real (BitVec.ofNat 32 i) = (value F.n i : ℝ) / 2^149 := by
  have e : (BitVec.ofNat 32 i).toNat = i := by rw [BitVec.toNat_ofNat]; omega
  unfold real
  rw [val_signed, e, ite_eq_right (by omega), Nat.mod_eq_of_lt h, Int.cast_natCast]

/-- A finite result is at least as close to `v` as every other finite word without a sign. -/
theorem Nearest.closest {v : ℝ} {y : BitVec 32} (h : Nearest v y) (fy : y.toNat < 0x7f800000)
    {i : ℕ} (hi : i < 0x7f800000) : |v - real y| ≤ |v - real (BitVec.ofNat 32 i)| := by
  have ry : real y = (value F.n y.toNat : ℝ) / 2^149 := by
    rw [← real_word (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [ry, real_word (by omega)]
  have half (i : ℕ) : cut i = ((value F.n i : ℝ)/2^149 + (value F.n (i+1) : ℝ)/2^149)/2 := by
    unfold cut mid; push_cast; ring
  have mono {a b : ℕ} (h : a ≤ b) : (value F.n a : ℝ)/2^149 ≤ (value F.n b : ℝ)/2^149 := by
    have : (value F.n a : ℝ) ≤ value F.n b := by exact_mod_cast value_le.mpr h
    gcongr
  rcases Nat.lt_trichotomy i y.toNat with lt | rfl | gt
  · have c := (h.2 (y.toNat-1) (by omega)).mp (by omega)
    have c : cut (y.toNat-1) ≤ v := by rcases c with c | c; exacts [c.le, c.1.le]
    rw [half, show y.toNat-1+1 = y.toNat by omega] at c
    have m1 := mono (show i ≤ y.toNat-1 by omega)
    have m2 := mono (show y.toNat-1 ≤ y.toNat by omega)
    rw [abs_le]
    constructor <;> cases abs_cases (v - (value F.n i : ℝ)/2^149) <;> linarith
  · exact le_refl _
  · have c := mt (h.2 y.toNat fy).mpr (Nat.lt_irrefl _)
    have c : v ≤ cut y.toNat := by
      by_contra n
      exact c (.inl (not_le.mp n))
    rw [half] at c
    have m1 := mono (show y.toNat+1 ≤ i by omega)
    have m2 := mono (show y.toNat ≤ y.toNat+1 by omega)
    rw [abs_le]
    constructor <;> cases abs_cases (v - (value F.n i : ℝ)/2^149) <;> linarith

/-- A number that a word represents. -/
theorem nearest_exact {v : ℝ} {y : BitVec 32} (h : y.toNat < 0x7f800000)
    (e : v = (value F.n y.toNat : ℝ) / 2^149) : Nearest v y := by
  refine ⟨h.le, fun i _ => ?_⟩
  have two : (2:ℝ)^150 = 2*2^149 := by norm_num
  have pos : (0:ℝ) < 2^149 := by positivity
  unfold cut mid
  rw [e, two]
  constructor
  · intro lt
    left
    have a : value F.n i < value F.n y.toNat := value_strict lt
    have b : value F.n (i+1) ≤ value F.n y.toNat := value_le.mpr lt
    have : ((value F.n i + value F.n (i+1) : ℕ) : ℝ) < 2*value F.n y.toNat := by
      exact_mod_cast (by omega)
    rw [div_lt_div_iff₀ (by positivity) pos]
    nlinarith
  · intro c
    by_contra n
    have a : value F.n y.toNat ≤ value F.n i := value_le.mpr (by omega)
    have b : value F.n y.toNat < value F.n (i+1) := value_strict (by omega)
    have : 2*(value F.n y.toNat : ℝ) < ((value F.n i + value F.n (i+1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega)
    have : (value F.n y.toNat : ℝ)/2^149 < ((value F.n i + value F.n (i+1) : ℕ) : ℝ)/(2*2^149) := by
      rw [div_lt_div_iff₀ pos (by positivity)]
      nlinarith
    rcases c with c | c <;> linarith [c]

/-- A real number that is close to `P*2^p/2^q`, on the scale of `Right`. -/
theorem nearest_of_right {P : ℤ} {g p q : ℕ} {y : BitVec 32} (h : Right P g p q y) {v : ℝ}
    (near : |v*2^q*2^(200+8*g) - P*2^p| ≤ 2^(120+8*g)*2^p) : Nearest v y := by
  refine ⟨h.1, fun i hi => ?_⟩
  have scale : (0:ℝ) < 2^q*2^(200+8*g) := by positivity
  have c : cut i*(2^q*2^(200+8*g)) = (mid i : ℝ)*2^(q+50+8*g) := by
    unfold cut
    rw [show 200+8*g = 150+(50+8*g) by omega, show q+50+8*g = q+(50+8*g) by omega,
      pow_add 2 150, pow_add 2 q]
    field_simp
  have near := abs_le.mp near
  rcases h.2 i hi with ⟨lt, s⟩ | ⟨ge, s⟩
  · have s : (mid i : ℝ)*2^(q+50+8*g) + 2^(120+8*g+p) < P*2^p := by exact_mod_cast s
    rw [pow_add 2 (120+8*g) p] at s
    refine ⟨fun _ => .inl (lt_of_mul_lt_mul_right ?_ scale.le), fun _ => lt⟩
    rw [c]; nlinarith
  · have s : (P:ℝ)*2^p + 2^(120+8*g+p) < mid i*2^(q+50+8*g) := by exact_mod_cast s
    rw [pow_add 2 (120+8*g) p] at s
    have lt : v < cut i := lt_of_mul_lt_mul_right (by rw [c]; nlinarith) scale.le
    constructor
    · intro n; omega
    · rintro (n | n)
      · linarith
      · linarith [n.1]

/-- Correct rounding of a nonzero real number of either sign. The result carries the sign of
`v`, also when it underflows to zero. Zero results of `v = 0` are stated separately. -/
def Rounds (v : ℝ) (y : BitVec 32) : Prop :=
  (0 < v ∧ Nearest v y) ∨
  (v < 0 ∧ 2^31 ≤ y.toNat ∧ Nearest (-v) (y &&& 0x7fffffff#32))

end AsIfReal
