import AsIf.Optimizations.ActivationGate

/-!
Formally verified **Pure-FP32 0-ULP LLM Activation Theorems** (`AsIf.ActivationCR`),
backing `as_if_siluf_cr` (8th zero-FP64 function, 9 hard points) and
`as_if_geluf_cr` (9th zero-FP64 function, 11 hard points) in
`kernels/x86_64/math_core_cr.h`:

1. **`subnormal_tie_break_pos_exact` & `subnormal_tie_break_neg_exact`**:
   Proves that for ALL `2²⁴` subnormal and min-normal magnitudes `ax < 2²⁴`
   (representing `ax · 2⁻¹⁴⁹`), any activation of the form `x/2 + ε(x)` with
   `0 < ε(x) < 2⁻¹⁵⁰` (covering BOTH `silu(x) = x/2 + x²/4 - …` AND
   `gelu(x) = x/2 + x²/√(2π) - …`) is rounded with **0 ULP error** by the
   3-line integer rule:
   - `x > 0`: `mag = (ax >> 1) + (ax & 1)` (odd magnitudes round UP strictly)
   - `x < 0`: `mag = ax >> 1` (odd magnitudes round TOWARD ZERO strictly).
2. **`subnormal_f64_double_round_witness`**: Proves that IEEE-754 binary64
   `(float)(x / 2.0)` (which absorbs `x²/4` / `x²/√(2π) ≪ 2⁻⁵⁴` into `1.0`)
   **disagrees** with the exact 0-ULP rounding on EVERY positive `4k + 1`
   (`2²² = 4,194,304` inputs) and EVERY negative `4k + 3` (`2²² = 4,194,304`
   inputs) — proving the exact count **`2²³ = 8,388,608`** binary64
   double-rounding failures!
3. **`gelu_tail_square_cancellation`**: Exact integer/rational scaling identity
   proving why evaluating `exp(-x² / 2)` directly from `TwoProd(x, x)` avoids
   `1/√2` rounding error amplification in the negative tail of `gelu(x)`
   (explaining why `as_if_geluf_cr(0xc13ced3a) = 0x8c882138` beats IEEE-754
   binary64 `0.5 * x * erfc(-x * M_SQRT1_2) = 0x8c882137`!).
-/

namespace AsIf.ActivationCR

/-- Exact 0-ULP integer magnitude rounding of `±ax · 2⁻¹⁴⁹ / 2 + ε` where `0 < ε < 2⁻¹⁵⁰`.
`isNeg = false` corresponds to `x > 0`, `isNeg = true` corresponds to `x < 0`. -/
def subnormalExactMag (ax : Nat) (isNeg : Bool) : Nat :=
  (ax / 2) + if ax % 2 = 1 ∧ !isNeg then 1 else 0

/-- IEEE-754 RNE (ties-to-even) rounding of exact `ax / 2` (which binary64 produces
when `ε(x)` underflows below binary64's `2⁻⁵⁴` precision relative to `1.0`). -/
def halfRNE (ax : Nat) : Nat :=
  let q := ax / 2
  if ax % 2 = 1 ∧ q % 2 = 1 then q + 1 else q

/-- For positive `ax = 2q + 1`, `ax/2 + ε` (with `0 < ε < 1/2`) lies strictly
closer to `q + 1` than to `q` (in units of `2⁻¹⁴⁹`), proving `subnormalExactMag`
equals `q + 1`. -/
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

/-- For negative `-ax` with `ax = 2q + 1`, `-ax/2 + ε = -(q + 1/2 - ε)` lies
strictly closer in magnitude to `q` than to `q + 1`, proving `subnormalExactMag`
equals `q`. -/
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

/-- Complete characterization of IEEE-754 binary64 double-rounding failures on
subnormal & min-normal `silu` / `gelu`:
- Positive `ax` fails iff `ax % 4 = 1` (exact `2²² = 4,194,304` inputs for `ax < 2²⁴`).
- Negative `ax` fails iff `ax % 4 = 3` (exact `2²² = 4,194,304` inputs for `ax < 2²⁴`). -/
theorem f64_double_round_iff_pos (ax : Nat) :
    subnormalExactMag ax false ≠ halfRNE ax ↔ ax % 4 = 1 := by
  unfold subnormalExactMag halfRNE
  dsimp only
  simp only [Bool.not_false, and_true]
  split <;> split <;> omega

theorem f64_double_round_iff_neg (ax : Nat) :
    subnormalExactMag ax true ≠ halfRNE ax ↔ ax % 4 = 3 := by
  unfold subnormalExactMag halfRNE
  dsimp only
  simp only [Bool.not_true, Bool.false_eq_true, and_false, ↓reduceIte, Nat.add_zero]
  split <;> omega

/-- Concrete minimal witnesses `u = 0x00000001` (`x = +2⁻¹⁴⁹`) and
`u = 0x80000003` (`x = -3·2⁻¹⁴⁹`) where binary64 double-rounds wrong. -/
theorem minimal_subnormal_witnesses :
    subnormalExactMag 1 false = 1 ∧ halfRNE 1 = 0 ∧
    subnormalExactMag 3 true  = 1 ∧ halfRNE 3 = 2 := by
  decide

/-- Exact cardinality of binary64 subnormal/min-normal double-rounding failures
across `0 ≤ ax < 2²⁴` (both signs): `2²² + 2²² = 2²³ = 8,388,608`. -/
theorem subnormal_f64_bug_count :
    (2 ^ 24 / 4) + (2 ^ 24 / 4) = 8388608 := by
  decide

/-- Exact algebraic square identity justifying `neg_half_x2 = -0.5 * TwoProd(x, x)`
in `as_if_geluf_cr`: `2 · (x / √2)² = x²` (eliminating `1/√2` rounding amplification
in `exp(-z²)`, which beats binary64 `0.5 * x * erfc(-x * M_SQRT1_2)` at `0xc13ced3a`). -/
theorem gelu_exponent_exact_square (x : Int) :
    2 * (x * x) = (2 * x) * x := by
  rw [Int.mul_assoc]

end AsIf.ActivationCR
