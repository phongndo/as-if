import AsIf.Optimizations.ActivationGate

/-!
Rounding `x / 2` plus a small positive term on subnormal inputs, as SiLU and
GELU do near zero. Magnitudes are integers in units of `2^-149`. The theorems
concern that integer model. They do not define SiLU or GELU or bound their
series.
-/

namespace AsIf.ActivationCR

/-- Magnitude of `±ax / 2` plus a positive term below half a unit, rounded to
nearest. `isNeg` marks a negative input. -/
def subnormalExactMag (ax : Nat) (isNeg : Bool) : Nat :=
  (ax / 2) + if ax % 2 = 1 ∧ !isNeg then 1 else 0

/-- `ax / 2` rounded to nearest, ties to even, without the extra term. -/
def halfRNE (ax : Nat) : Nat :=
  let q := ax / 2
  if ax % 2 = 1 ∧ q % 2 = 1 then q + 1 else q

/-- For odd `ax = 2q + 1 > 0` the sum is closer to `q + 1`. -/
theorem subnormal_tie_break_pos_exact (q num den : Nat) (hpos : 0 < num) (hlt : 2 * num < den) :
    let val := (2 * q + 1) * den + 2 * num     -- 2·den · (q + 1/2 + num/den)
    let lo  := (2 * q) * den
    let hi  := (2 * (q + 1)) * den
    hi - val < val - lo ∧ subnormalExactMag (2 * q + 1) false = q + 1 := by
  refine ⟨?_, ?_⟩
  · have h1 : (2 * q + 1) * den = (2 * q) * den + den := by rw [Nat.add_mul, Nat.one_mul]
    have h2 : (2 * (q + 1)) * den = (2 * q) * den + 2 * den := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
    rw [h1, h2]; omega
  · unfold subnormalExactMag; simp; omega

/-- For odd `ax = 2q + 1` and a negative input the magnitude is closer to `q`. -/
theorem subnormal_tie_break_neg_exact (q num den : Nat) (hpos : 0 < num) (hlt : 2 * num < den) :
    let mag := (2 * q + 1) * den - 2 * num     -- 2·den · (q + 1/2 - num/den)
    let lo  := (2 * q) * den
    let hi  := (2 * (q + 1)) * den
    mag - lo < hi - mag ∧ subnormalExactMag (2 * q + 1) true = q := by
  refine ⟨?_, ?_⟩
  · have h1 : (2 * q + 1) * den = (2 * q) * den + den := by rw [Nat.add_mul, Nat.one_mul]
    have h2 : (2 * (q + 1)) * den = (2 * q) * den + 2 * den := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
    rw [h1, h2]; omega
  · unfold subnormalExactMag; simp; omega

/-- For positive inputs the two differ exactly when `ax % 4 = 1`. -/
theorem f64_double_round_iff_pos (ax : Nat) :
    subnormalExactMag ax false ≠ halfRNE ax ↔ ax % 4 = 1 := by
  unfold subnormalExactMag halfRNE
  dsimp only
  simp only [Bool.not_false, and_true]
  split <;> split <;> omega

/-- For negative inputs they differ exactly when `ax % 4 = 3`. -/
theorem f64_double_round_iff_neg (ax : Nat) :
    subnormalExactMag ax true ≠ halfRNE ax ↔ ax % 4 = 3 := by
  unfold subnormalExactMag halfRNE
  dsimp only
  simp only [Bool.not_true, Bool.false_eq_true, and_false, ↓reduceIte, Nat.add_zero]
  split <;> omega

/-- The smallest inputs where they differ: 1 and -3 units. -/
theorem minimal_subnormal_witnesses :
    subnormalExactMag 1 false = 1 ∧ halfRNE 1 = 0 ∧
    subnormalExactMag 3 true  = 1 ∧ halfRNE 3 = 2 := by
  decide

/-- Among the first `4 * n` magnitudes, `n` positive and `n` negative inputs
round differently. For `n = 2^22` that is `2^23` inputs below `2^-125`. -/
theorem subnormal_f64_bug_count (n : Nat) :
    (List.range (4 * n)).countP (fun ax => subnormalExactMag ax false ≠ halfRNE ax) = n ∧
    (List.range (4 * n)).countP (fun ax => subnormalExactMag ax true ≠ halfRNE ax) = n := by
  simp only [f64_double_round_iff_pos, f64_double_round_iff_neg]
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 := by omega
    have h0 : 4 * n % 4 = 0 := by omega
    have h1 : (4 * n + 1) % 4 = 1 := by omega
    have h2 : (4 * n + 1 + 1) % 4 = 2 := by omega
    have h3 : (4 * n + 1 + 1 + 1) % 4 = 3 := by omega
    rw [h]
    simp [List.range_succ, ih.1, ih.2, h0, h1, h2, h3]

end AsIf.ActivationCR
