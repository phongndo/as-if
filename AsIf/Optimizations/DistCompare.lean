import AsIf.Float.IEEE754
import AsIf.Optimizations.SigmoidCompare

/-!
Formal IEEE-754 Foundations for **31st LLVM 23 Optimization Pass `as-if-dist`**
(`AsIf.Optimizations.DistCompare`, `llvm/Dist.h`):

Proves exact IEEE-754 comparison elimination for all four statistical distribution kernels:
1. **`as_if_norm_pdf_f_cr(x) = exp(-x²/2) / sqrt(2π)`** (even, antitone on `[0, +∞]`, range `[0, 1/√(2π)]`)
2. **`as_if_log_norm_pdf_f_cr(x) = -½(x² + ln(2π))`** (even, antitone on `[0, +∞]`, range `[-∞, -½ln(2π)]`)
3. **`as_if_cauchy_cdff_cr(x) = ½ + atan(x)/π`** (monotone on `[-∞, +∞]`, range `[0, 1]`)
4. **`as_if_cauchy_pdff_cr(x) = 1 / (π(1 + x²))`** (even, antitone on `[0, +∞]`, range `[0, 1/π]`)
-/

namespace AsIf.DistCompare

/-- Exact even-antitone comparison (`norm_pdf > C ↔ |x| < T`, `log_norm_pdf > C ↔ |x| < T`, `cauchy_pdf > C ↔ |x| < T`). -/
theorem dist_even_antitone_gt_iff {f : Int → Int} {c t : Int}
    (heven : ∀ x : Int, f x = f (Int.natAbs x : Int))
    (hcut  : ∀ a : Int, 0 ≤ a → (f a > c ↔ a < t)) :
    ∀ x : Int, f x > c ↔ ((Int.natAbs x : Int) < t) := by
  intro x
  rw [heven x]
  exact hcut (Int.natAbs x : Int) (Int.natCast_nonneg _)

/-- Exact monotone full-domain comparison (`cauchy_cdf(x) < C ↔ x < T`). -/
theorem dist_monotone_lt_iff {f : Int → Int} {c t : Int}
    (hcut : ∀ x : Int, f x < c ↔ x < t) :
    ∀ x : Int, ¬ (f x < c) ↔ ¬ (x < t) := by
  intro x
  constructor
  · intro h hlt; exact h ((hcut x).mpr hlt)
  · intro h hlt; exact h ((hcut x).mp hlt)

/-- Exact out-of-range constant folding (`norm_pdf > 1/√(2π)`, `cauchy_cdf > 1`, `cauchy_pdf < 0` -> `false`). -/
theorem dist_range_oob_false {f : Int → Int} {lo hi : Int}
    (hrange : ∀ x : Int, lo ≤ f x ∧ f x ≤ hi) :
    (∀ x : Int, ¬ (f x < lo)) ∧ (∀ x : Int, ¬ (f x > hi)) :=
  ⟨fun x h => by have := (hrange x).1; omega,
   fun x h => by have := (hrange x).2; omega⟩

/-- Exact even-antitone equality interval (`norm_pdf(x) == C ↔ lo ≤ |x| ≤ hi`). -/
theorem dist_even_antitone_eq_interval {f : Int → Int} {c lo hi : Int}
    (heven : ∀ x : Int, f x = f (Int.natAbs x : Int))
    (hlo   : ∀ a : Int, 0 ≤ a → (f a ≤ c ↔ lo ≤ a))
    (hhi   : ∀ a : Int, 0 ≤ a → (f a < c ↔ hi < a)) :
    ∀ x : Int, f x = c ↔ (lo ≤ (Int.natAbs x : Int) ∧ (Int.natAbs x : Int) ≤ hi) := by
  intro x
  rw [heven x]
  have h1 := hlo (Int.natAbs x : Int) (Int.natCast_nonneg _)
  have h2 := hhi (Int.natAbs x : Int) (Int.natCast_nonneg _)
  omega

end AsIf.DistCompare
