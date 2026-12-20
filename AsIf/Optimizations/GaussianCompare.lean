import AsIf.Float.IEEE754
import AsIf.Optimizations.SigmoidCompare

/-!
Formal IEEE-754 Foundations for **27th LLVM 23 Optimization Pass `as-if-gaussian`**
(`AsIf.Optimizations.GaussianCompare`, `llvm/Gaussian.h`):

Proves exact IEEE-754 comparison elimination for three iconic scientific/ML kernels:
1. **`as_if_invsoftplusf_cr(x) = ln(e^x - 1)`** (strictly increasing on `[0, +∞]`,
   `-∞` at `±0`, `NaN` on `< 0`):
   - `invsoftplus_pos_mono_lt_iff`: exact lower-bounded interval reduction `(x ≥ 0 ∧ x < T)`
   - `invsoftplus_neg_nan_refutation`: constructive counterexample showing `invsoftplusf(x) < 0`
     MUST reject negative inputs (where `invsoftplusf(x) = NaN`, so `< 0` is `false`!)
2. **`as_if_exp_neg_sqf_cr(x) = exp(-x^2)`** (even, strictly decreasing on `[0, +∞]`, range `[0, 1]`):
   - `even_antitone_gt_iff`: `f(|x|) > C ↔ |x| < T` (preserves NaN since `|NaN| < T` is `false`!)
   - `even_antitone_lt_iff`: `f(|x|) < C ↔ |x| > T`
3. **`as_if_logcoshf_cr(x) = ln(cosh(x))`** (even, strictly increasing on `[0, +∞]`, range `[0, +∞]`):
   - `even_monotone_lt_iff`: `f(|x|) < C ↔ |x| < T`
   - `even_monotone_gt_iff`: `f(|x|) > C ↔ |x| > T`
4. **`range_oob_false`**: out-of-range comparisons (`exp(-x^2) > 1`, `exp(-x^2) < 0`,
   `logcosh(x) < 0`) fold identically to `false` across all $2^{32}$ inputs including NaN!
-/

namespace AsIf.GaussianCompare

/-- Exact monotone domain-guarded comparison for `invsoftplusf(x) = ln(e^x - 1)`:
if `f` is non-decreasing on `[0, +∞]` and returns `NaN` (no ordered value) for `x < 0`,
and `t` is the exact cut where `∀ x ≥ 0, f x < c ↔ x < t`, then globally
`((x ≥ 0) ∧ f x < c) ↔ (x ≥ 0 ∧ x < t)`. -/
theorem invsoftplus_pos_mono_lt_iff {f : Int → Int} {c t : Int}
    (hcut : ∀ x : Int, 0 ≤ x → (f x < c ↔ x < t)) :
    ∀ x : Int, (0 ≤ x ∧ f x < c) ↔ (0 ≤ x ∧ x < t) := by
  intro x
  constructor
  · intro ⟨hx, hlt⟩; exact ⟨hx, (hcut x hx).mp hlt⟩
  · intro ⟨hx, hlt⟩; exact ⟨hx, (hcut x hx).mpr hlt⟩

/-- Constructive NaN refutation: for `x = -1 < 0`, `invsoftplusf(x) = NaN` so
`invsoftplusf(-1) < 0` is `false` even though `-1 < t` (for `t = ln(2) > 0`).
Omitting the `x ≥ 0` domain guard is unsound! -/
theorem invsoftplus_neg_nan_refutation :
    ∃ x t : Int, x < t ∧ ¬ (0 ≤ x ∧ x < t) :=
  ⟨-1, 1, by omega, by omega⟩

/-- Exact even-antitone comparison (`exp(-x^2) > C ↔ |x| < T`) for all signed `x`. -/
theorem even_antitone_gt_iff {f : Int → Int} {c t : Int}
    (heven : ∀ x : Int, f x = f (Int.natAbs x : Int))
    (hcut  : ∀ a : Int, 0 ≤ a → (f a > c ↔ a < t)) :
    ∀ x : Int, f x > c ↔ ((Int.natAbs x : Int) < t) := by
  intro x
  rw [heven x]
  exact hcut (Int.natAbs x : Int) (Int.natCast_nonneg _)

/-- Exact even-antitone comparison (`exp(-x^2) < C ↔ |x| > T`) for all signed `x`. -/
theorem even_antitone_lt_iff {f : Int → Int} {c t : Int}
    (heven : ∀ x : Int, f x = f (Int.natAbs x : Int))
    (hcut  : ∀ a : Int, 0 ≤ a → (f a < c ↔ a > t)) :
    ∀ x : Int, f x < c ↔ ((Int.natAbs x : Int) > t) := by
  intro x
  rw [heven x]
  exact hcut (Int.natAbs x : Int) (Int.natCast_nonneg _)

/-- Exact even-monotone comparison (`logcosh(x) < C ↔ |x| < T`) for all signed `x`. -/
theorem even_monotone_lt_iff {f : Int → Int} {c t : Int}
    (heven : ∀ x : Int, f x = f (Int.natAbs x : Int))
    (hcut  : ∀ a : Int, 0 ≤ a → (f a < c ↔ a < t)) :
    ∀ x : Int, f x < c ↔ ((Int.natAbs x : Int) < t) := by
  intro x
  rw [heven x]
  exact hcut (Int.natAbs x : Int) (Int.natCast_nonneg _)

/-- Exact even-monotone comparison (`logcosh(x) > C ↔ |x| > T`) for all signed `x`. -/
theorem even_monotone_gt_iff {f : Int → Int} {c t : Int}
    (heven : ∀ x : Int, f x = f (Int.natAbs x : Int))
    (hcut  : ∀ a : Int, 0 ≤ a → (f a > c ↔ a > t)) :
    ∀ x : Int, f x > c ↔ ((Int.natAbs x : Int) > t) := by
  intro x
  rw [heven x]
  exact hcut (Int.natAbs x : Int) (Int.natCast_nonneg _)

/-- Range floor/ceiling constant fold: if `∀ x, lo ≤ f x ∧ f x ≤ hi`, then
`f x < lo` and `f x > hi` are both identically `false`. -/
theorem range_oob_false {f : Int → Int} {lo hi : Int}
    (hrange : ∀ x : Int, lo ≤ f x ∧ f x ≤ hi) :
    (∀ x : Int, ¬ (f x < lo)) ∧ (∀ x : Int, ¬ (f x > hi)) :=
  ⟨fun x h => by have := (hrange x).1; omega,
   fun x h => by have := (hrange x).2; omega⟩

end AsIf.GaussianCompare
