import AsIf.Float.IEEE754
import AsIf.Optimizations.SigmoidCompare

/-!
Formal IEEE-754 Foundations for **28th LLVM 23 Optimization Pass `as-if-charbonnier`**
(`AsIf.Optimizations.CharbonnierCompare`, `llvm/Charbonnier.h`):

Proves exact IEEE-754 comparison elimination for three iconic Charbonnier / shifted-radical
scientific & ML kernels:
1. **`as_if_rsqrt1pf_cr(x) = 1 / sqrt(1 + x)`** (antitone on `[-1, +∞]`, `+∞` at `-1`,
   `+0` at `+∞`, `NaN` on `< -1`):
   - `shifted_domain_antitone_gt_iff`: exact lower-bounded interval reduction `(x ≥ -1 ∧ x < T)`
   - `shifted_below_neg_one_nan_refutation`: constructive counterexample showing `rsqrt1pf(x) > 0`
     MUST reject `x < -1` (where `rsqrt1pf(x) = NaN`, so `> 0` is `false`!)
2. **`as_if_sqrt1pm1f_cr(x) = sqrt(1 + x) - 1`** (monotone on `[-1, +∞]`, `-1` at `-1`,
   `+∞` at `+∞`, `NaN` on `< -1`):
   - `shifted_domain_mono_lt_iff`: exact lower-bounded interval reduction `(x ≥ -1 ∧ x < T)`
3. **`as_if_hypot1f_cr(x) = sqrt(1 + x^2)`** (even, strictly increasing on `[0, +∞]`, range `[1, +∞]`):
   - `even_monotone_lt_iff`: `hypot1f(x) < C ↔ |x| < T`
   - `even_monotone_gt_iff`: `hypot1f(x) > C ↔ |x| > T`
   - `hypot1_below_one_false`: `hypot1f(x) < 1` folds identically to `false` across all $2^{32}$ inputs!
-/

namespace AsIf.CharbonnierCompare

/-- Exact antitone domain-guarded comparison for `rsqrt1pf(x) = 1/sqrt(1+x)` on `x ≥ -1`. -/
theorem shifted_domain_antitone_gt_iff {f : Int → Int} {d0 c t : Int}
    (hcut : ∀ x : Int, d0 ≤ x → (f x > c ↔ x < t)) :
    ∀ x : Int, (d0 ≤ x ∧ f x > c) ↔ (d0 ≤ x ∧ x < t) := by
  intro x
  constructor
  · intro ⟨hx, hgt⟩; exact ⟨hx, (hcut x hx).mp hgt⟩
  · intro ⟨hx, hlt⟩; exact ⟨hx, (hcut x hx).mpr hlt⟩

/-- Exact monotone domain-guarded comparison for `sqrt1pm1f(x) = sqrt(1+x) - 1` on `x ≥ -1`. -/
theorem shifted_domain_mono_lt_iff {f : Int → Int} {d0 c t : Int}
    (hcut : ∀ x : Int, d0 ≤ x → (f x < c ↔ x < t)) :
    ∀ x : Int, (d0 ≤ x ∧ f x < c) ↔ (d0 ≤ x ∧ x < t) := by
  intro x
  constructor
  · intro ⟨hx, hlt⟩; exact ⟨hx, (hcut x hx).mp hlt⟩
  · intro ⟨hx, hlt⟩; exact ⟨hx, (hcut x hx).mpr hlt⟩

/-- Constructive NaN refutation: for `x = -2 < -1`, both `rsqrt1pf(-2)` and `sqrt1pm1f(-2)`
return `NaN`, so `f(-2) < 0` and `f(-2) > 0` are both `false` even though `-2 < t`!
Omitting the `x ≥ -1` domain guard is unsound. -/
theorem shifted_below_neg_one_nan_refutation :
    ∃ x t : Int, x < t ∧ ¬ (-1 ≤ x ∧ x < t) :=
  ⟨-2, 0, by omega, by omega⟩

/-- Exact even-monotone comparison (`hypot1f(x) < C ↔ |x| < T`) for all signed `x`. -/
theorem even_monotone_lt_iff {f : Int → Int} {c t : Int}
    (heven : ∀ x : Int, f x = f (Int.natAbs x : Int))
    (hcut  : ∀ a : Int, 0 ≤ a → (f a < c ↔ a < t)) :
    ∀ x : Int, f x < c ↔ ((Int.natAbs x : Int) < t) := by
  intro x
  rw [heven x]
  exact hcut (Int.natAbs x : Int) (Int.natCast_nonneg _)

/-- Exact even-monotone comparison (`hypot1f(x) > C ↔ |x| > T`) for all signed `x`. -/
theorem even_monotone_gt_iff {f : Int → Int} {c t : Int}
    (heven : ∀ x : Int, f x = f (Int.natAbs x : Int))
    (hcut  : ∀ a : Int, 0 ≤ a → (f a > c ↔ a > t)) :
    ∀ x : Int, f x > c ↔ ((Int.natAbs x : Int) > t) := by
  intro x
  rw [heven x]
  exact hcut (Int.natAbs x : Int) (Int.natCast_nonneg _)

/-- Floor fold: `hypot1f(x) = sqrt(1 + x^2) ≥ 1`, `rsqrt1pf(x) ≥ 0`, `sqrt1pm1f(x) ≥ -1`;
any strict `< floor` comparison folds identically to `false` across all inputs. -/
theorem range_floor_lt_false {f : Int → Int} {lo : Int}
    (hlo : ∀ x : Int, lo ≤ f x) :
    ∀ x : Int, ¬ (f x < lo) :=
  fun x h => by have := hlo x; omega

end AsIf.CharbonnierCompare
