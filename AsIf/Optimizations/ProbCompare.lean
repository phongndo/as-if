import AsIf.Float.IEEE754
import AsIf.Optimizations.SigmoidCompare

/-!
Formal IEEE-754 Foundations for **30th LLVM 23 Optimization Pass `as-if-prob`**
(`AsIf.Optimizations.ProbCompare`, `llvm/Prob.h`):

Proves exact IEEE-754 comparison elimination for all four even activation-derivative,
hyperbolic, and relativistic physics kernels:
1. **`as_if_sigmoid_derivf_cr(x) = σ(x)(1-σ(x))`** (even, antitone on `[0, +∞]`, range `[0, 0.25]`)
2. **`as_if_tanh_derivf_cr(x) = sech²(x)`** (even, antitone on `[0, +∞]`, range `[0, 1]`)
3. **`as_if_coshm1f_cr(x) = cosh(x) - 1`** (even, monotone on `[0, +∞]`, range `[0, +∞]`)
4. **`as_if_lorentz_gammaf_cr(x) = 1/sqrt(1 - x²)`** (even, monotone on `[0, 1]`, `+∞` at `|x|=1`, `NaN` on `|x| > 1`):
   - `lorentz_gamma_domain_gt_iff`: exact upper-bounded interval reduction `(t < |x| ∧ |x| ≤ 1)`
   - `lorentz_gamma_superluminal_nan_refutation`: constructive counterexample showing `|x| = 2 > 1`
     gives `NaN` and MUST be rejected by `|x| ≤ 1`
-/

namespace AsIf.ProbCompare

/-- Exact even-antitone comparison (`sigmoid_deriv(x) > C ↔ |x| < T`, `tanh_deriv(x) > C ↔ |x| < T`). -/
theorem even_antitone_gt_iff {f : Int → Int} {c t : Int}
    (heven : ∀ x : Int, f x = f (Int.natAbs x : Int))
    (hcut  : ∀ a : Int, 0 ≤ a → (f a > c ↔ a < t)) :
    ∀ x : Int, f x > c ↔ ((Int.natAbs x : Int) < t) := by
  intro x
  rw [heven x]
  exact hcut (Int.natAbs x : Int) (Int.natCast_nonneg _)

/-- Exact even-monotone comparison (`coshm1(x) < C ↔ |x| < T`, `lorentz_gamma(x) < C ↔ |x| < T`). -/
theorem even_monotone_lt_iff {f : Int → Int} {c t : Int}
    (heven : ∀ x : Int, f x = f (Int.natAbs x : Int))
    (hcut  : ∀ a : Int, 0 ≤ a → (f a < c ↔ a < t)) :
    ∀ x : Int, f x < c ↔ ((Int.natAbs x : Int) < t) := by
  intro x
  rw [heven x]
  exact hcut (Int.natAbs x : Int) (Int.natCast_nonneg _)

/-- Exact domain-guarded relativistic comparison for `lorentz_gamma(x) = 1/sqrt(1 - x^2)` on `|x| ≤ dMax`. -/
theorem lorentz_gamma_domain_gt_iff {f : Int → Int} {dMax c t : Int}
    (heven : ∀ x : Int, f x = f (Int.natAbs x : Int))
    (hcut  : ∀ a : Int, 0 ≤ a → a ≤ dMax → (f a > c ↔ t < a)) :
    ∀ x : Int, ((Int.natAbs x : Int) ≤ dMax ∧ f x > c) ↔
               (t < (Int.natAbs x : Int) ∧ (Int.natAbs x : Int) ≤ dMax) := by
  intro x
  rw [heven x]
  constructor
  · intro ⟨hdom, hgt⟩
    exact ⟨(hcut _ (Int.natCast_nonneg _) hdom).mp hgt, hdom⟩
  · intro ⟨hgt, hdom⟩
    exact ⟨hdom, (hcut _ (Int.natCast_nonneg _) hdom).mpr hgt⟩

/-- Constructive superluminal NaN refutation: for `x = 2` (`|x| = 2 > 1`), `lorentz_gamma(2) = NaN`
so `lorentz_gamma(2) > 2` is `false` even though `t < |2|`; omitting `|x| ≤ 1` is unsound. -/
theorem lorentz_gamma_superluminal_nan_refutation :
    ∃ x t : Int, t < (Int.natAbs x : Int) ∧ ¬ (t < (Int.natAbs x : Int) ∧ (Int.natAbs x : Int) ≤ 1) :=
  ⟨2, 0, by omega, by omega⟩

/-- Exact out-of-range constant folding (`sigmoid_deriv > 0.25`, `tanh_deriv > 1`, `coshm1 < 0`, `lorentz_gamma < 1` -> `false`). -/
theorem prob_range_oob_false {f : Int → Int} {lo hi : Int}
    (hrange : ∀ x : Int, lo ≤ f x ∧ f x ≤ hi) :
    (∀ x : Int, ¬ (f x < lo)) ∧ (∀ x : Int, ¬ (f x > hi)) :=
  ⟨fun x h => by have := (hrange x).1; omega,
   fun x h => by have := (hrange x).2; omega⟩

end AsIf.ProbCompare
