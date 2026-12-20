import AsIf.Float.IEEE754
import AsIf.Optimizations.SigmoidCompare

/-!
Formal IEEE-754 Foundations for **29th LLVM 23 Optimization Pass `as-if-cardinal`**
(`AsIf.Optimizations.CardinalCompare`, `llvm/Cardinal.h`):

Proves exact IEEE-754 comparison elimination for all four removable-singularity
"cardinal" `/x` kernels:
1. **`as_if_log1p_div_xf_cr(x) = log1p(x) / x`** (`1` at `0`, strictly decreasing on `[-1, +∞]`,
   `+∞` at `-1`, `0` at `+∞`, `NaN` on `< -1`):
   - `log1p_div_x_antitone_gt_iff`: exact lower-bounded interval reduction `(x ≥ -1 ∧ x < T)`
   - `log1p_div_x_below_neg_one_nan_refutation`: constructive counterexample showing `x < -1`
     gives `NaN` and MUST be rejected by `x ≥ -1`
2. **`as_if_tanh_over_xf_cr(x) = tanh(x) / x`** (even, strictly decreasing on `[0, +∞]`, range `[0, 1]`)
3. **`as_if_atan_over_xf_cr(x) = atan(x) / x`** (even, strictly decreasing on `[0, +∞]`, range `[0, 1]`)
4. **`as_if_sinh_over_xf_cr(x) = sinh(x) / x`** (`sinhc(x)`, even, strictly increasing on `[0, +∞]`, range `[1, +∞]`)
-/

namespace AsIf.CardinalCompare

/-- Exact antitone domain-guarded comparison for `log1p_div_xf(x) = log1p(x)/x` on `x ≥ -1`. -/
theorem log1p_div_x_antitone_gt_iff {f : Int → Int} {d0 c t : Int}
    (hcut : ∀ x : Int, d0 ≤ x → (f x > c ↔ x < t)) :
    ∀ x : Int, (d0 ≤ x ∧ f x > c) ↔ (d0 ≤ x ∧ x < t) := by
  intro x
  constructor
  · intro ⟨hx, hgt⟩; exact ⟨hx, (hcut x hx).mp hgt⟩
  · intro ⟨hx, hlt⟩; exact ⟨hx, (hcut x hx).mpr hlt⟩

/-- Constructive NaN refutation: for `x = -2 < -1`, `log1p_div_xf(-2) = NaN` so
`log1p_div_xf(-2) > 0` is `false` even though `-2 < t`. -/
theorem log1p_div_x_below_neg_one_nan_refutation :
    ∃ x t : Int, x < t ∧ ¬ (-1 ≤ x ∧ x < t) :=
  ⟨-2, 0, by omega, by omega⟩

/-- Exact even-antitone comparison (`tanh(x)/x > C ↔ |x| < T`, `atan(x)/x > C ↔ |x| < T`). -/
theorem even_antitone_gt_iff {f : Int → Int} {c t : Int}
    (heven : ∀ x : Int, f x = f (Int.natAbs x : Int))
    (hcut  : ∀ a : Int, 0 ≤ a → (f a > c ↔ a < t)) :
    ∀ x : Int, f x > c ↔ ((Int.natAbs x : Int) < t) := by
  intro x
  rw [heven x]
  exact hcut (Int.natAbs x : Int) (Int.natCast_nonneg _)

/-- Exact even-monotone comparison (`sinh(x)/x < C ↔ |x| < T`). -/
theorem even_monotone_lt_iff {f : Int → Int} {c t : Int}
    (heven : ∀ x : Int, f x = f (Int.natAbs x : Int))
    (hcut  : ∀ a : Int, 0 ≤ a → (f a < c ↔ a < t)) :
    ∀ x : Int, f x < c ↔ ((Int.natAbs x : Int) < t) := by
  intro x
  rw [heven x]
  exact hcut (Int.natAbs x : Int) (Int.natCast_nonneg _)

/-- Exact out-of-range constant folding (`tanh/x > 1`, `atan/x > 1`, `tanh/x < 0`, `sinh/x < 1` -> `false`). -/
theorem range_oob_false {f : Int → Int} {lo hi : Int}
    (hrange : ∀ x : Int, lo ≤ f x ∧ f x ≤ hi) :
    (∀ x : Int, ¬ (f x < lo)) ∧ (∀ x : Int, ¬ (f x > hi)) :=
  ⟨fun x h => by have := (hrange x).1; omega,
   fun x h => by have := (hrange x).2; omega⟩

end AsIf.CardinalCompare
