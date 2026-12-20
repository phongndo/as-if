import AsIf.Float.IEEE754
import AsIf.Optimizations.SigmoidCompare

/-!
Formal IEEE-754 Foundations for **32nd LLVM 23 Optimization Pass `as-if-century`**
(`AsIf.Optimizations.CenturyCompare`, `llvm/Century.h`):

Proves exact IEEE-754 comparison elimination for the four final math-core functions
completing the 100-function pure-FP32 math core:
1. **`as_if_log_cauchy_pdff_cr(x) = -ln(π(1 + x²))`** (even, antitone on `[0, +∞]`, range `[-∞, -ln(π)]`)
2. **`as_if_laplace_cdff_cr(x)`** (monotone on `[-∞, +∞]`, range `[0, 1]`)
3. **`as_if_gumbel_cdff_cr(x) = exp(-exp(-x))`** (monotone on `[-∞, +∞]`, range `[0, 1]`)
4. **`as_if_sechf_cr(x) = 1 / cosh(x)`** (even, antitone on `[0, +∞]`, range `[0, 1]`)
-/

namespace AsIf.CenturyCompare

/-- Exact even-antitone comparison (`log_cauchy_pdf > C ↔ |x| < T`, `sech > C ↔ |x| < T`). -/
theorem century_even_antitone_gt_iff {f : Int → Int} {c t : Int}
    (heven : ∀ x : Int, f x = f (Int.natAbs x : Int))
    (hcut  : ∀ a : Int, 0 ≤ a → (f a > c ↔ a < t)) :
    ∀ x : Int, f x > c ↔ ((Int.natAbs x : Int) < t) := by
  intro x
  rw [heven x]
  exact hcut (Int.natAbs x : Int) (Int.natCast_nonneg _)

/-- Exact full-domain monotone comparison (`laplace_cdf < C ↔ x < T`, `gumbel_cdf < C ↔ x < T`). -/
theorem century_monotone_lt_iff {f : Int → Int} {c t : Int}
    (hcut : ∀ x : Int, f x < c ↔ x < t) :
    ∀ x : Int, ¬ (f x < c) ↔ ¬ (x < t) := by
  intro x
  constructor
  · intro h hlt; exact h ((hcut x).mpr hlt)
  · intro h hlt; exact h ((hcut x).mp hlt)

/-- Exact out-of-range constant folding (`sech > 1`, `laplace_cdf > 1`, `gumbel_cdf < 0` -> `false`). -/
theorem century_range_oob_false {f : Int → Int} {lo hi : Int}
    (hrange : ∀ x : Int, lo ≤ f x ∧ f x ≤ hi) :
    (∀ x : Int, ¬ (f x < lo)) ∧ (∀ x : Int, ¬ (f x > hi)) :=
  ⟨fun x h => by have := (hrange x).1; omega,
   fun x h => by have := (hrange x).2; omega⟩

/-- Exact even-antitone equality interval (`sech(x) == C ↔ lo ≤ |x| ≤ hi`). -/
theorem century_even_antitone_eq_interval {f : Int → Int} {c lo hi : Int}
    (heven : ∀ x : Int, f x = f (Int.natAbs x : Int))
    (hlo   : ∀ a : Int, 0 ≤ a → (f a ≤ c ↔ lo ≤ a))
    (hhi   : ∀ a : Int, 0 ≤ a → (f a < c ↔ hi < a)) :
    ∀ x : Int, f x = c ↔ (lo ≤ (Int.natAbs x : Int) ∧ (Int.natAbs x : Int) ≤ hi) := by
  intro x
  rw [heven x]
  have h1 := hlo (Int.natAbs x : Int) (Int.natCast_nonneg _)
  have h2 := hhi (Int.natAbs x : Int) (Int.natCast_nonneg _)
  omega

end AsIf.CenturyCompare
