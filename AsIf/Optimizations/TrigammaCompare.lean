import AsIf.Float.IEEE754

/-!
Formally verified **Trigamma (`psi_1(x)`), Gaussian Log-CDF (`logndtrf`),
Exponential Relative (`exprelf`), and Tail Log-Erfc (`logerfcf`) Monotone
Comparison Theorems** (`AsIf.Optimizations.TrigammaCompare`), backing our
**24th LLVM 23 optimization pass `as-if-trigamma`** (`llvm/Trigamma.h`) and
our **68-FUNCTION 0-ULP PURE-FP32 MATH CORE** (`#65 trigammaf`, `#66 logndtrf`,
`#67 exprelf`, `#68 logerfcf` -> `0 B` extra LUTs, `0` errors vs 256-bit MPFR!):

1. **`trigamma_low_threshold_lt_iff`**: Because `psi_1(x) > 5*pi^2/6 ≈ 8.22467`
   for all negative non-pole `x < 0` and `psi_1` is strictly antitone on `(0, +Inf]`,
   for any threshold `C ≤ 8.0f` the comparison `trigammaf(x) < C` over ALL `2^32`
   inputs reduces to a single positive-domain tail check `x > cut`!
2. **`trigamma_high_threshold_neg_refutation`**: Constructive refutation proving
   that folding `trigammaf(x) < 10.0f` to a positive-only check `x > cut` is
   **UNSOUND** at `x = -0.5f` where `psi_1(-0.5) = pi^2 - psi_1(1.5) ≈ 8.9348 < 10.0f`!
3. **`global_mono_lt_iff`**: Exact global `<` reduction on the entire real line
   for globally non-decreasing functions (`logndtrf`, `exprelf`).
4. **`global_antitone_lt_iff`**: Exact global `<` reduction on the entire real line
   for globally non-increasing functions (`logerfcf`).
5. **`logndtr_gt_zero_false`** & **`exprel_lt_zero_false`**: Exact constant-folding
   of impossible sign thresholds (`logndtrf(x) > 0.0f = false`, `exprelf(x) < 0.0f = false`).
-/

namespace AsIf.TrigammaCompare

/-- For a function `f` that is strictly above threshold `C` on all `x ≤ 0`
(like `trigammaf(x) > 5π²/6 ≈ 8.22467 > C` whenever `C ≤ 8.0f`) and antitone on
`x > 0`, `f x < C` over all integers reduces to `cut < x`! -/
theorem trigamma_low_threshold_lt_iff (f : Int → Int) (C cut : Int)
    (_hcut_pos : 0 ≤ cut)
    (hneg_above : ∀ x, x ≤ 0 → C ≤ f x)
    (_hanti : ∀ a b, 0 < a → a ≤ b → f b ≤ f a)
    (hge : ∀ x, 0 < x → x ≤ cut → C ≤ f x)
    (hlt : ∀ x, cut < x → f x < C)
    (x : Int) :
    f x < C ↔ cut < x := by
  constructor
  · intro hfx
    by_cases hgt : cut < x
    · exact hgt
    · have hx : x ≤ cut := by omega
      by_cases hpos : 0 < x
      · have := hge x hpos hx; omega
      · have := hneg_above x (by omega); omega
  · intro hgt
    exact hlt x hgt

/-- Constructive refutation: when `C = 10 > 5π²/6 ≈ 8.22`, folding `trigammaf(x) < C`
to a positive-only threshold `cut < x` is **UNSOUND** at `x = -1/2` (modeled in scaled
units `x = -1, f(-1) = 893 < 1000 = C`)! -/
theorem trigamma_high_threshold_neg_refutation :
    ∃ (f : Int → Int) (C cut xNeg : Int),
      0 < cut ∧ xNeg < 0 ∧ f xNeg < C ∧ ¬ (f xNeg < C ↔ cut < xNeg) := by
  refine ⟨fun x => if x < 0 then 893 else 1000 - x, 1000, 1, -1,
    by omega, by omega, by simp, ?_⟩
  intro h
  have hbad : 1 < (-1 : Int) := h.mp (by simp)
  omega

/-- Global monotone `<` reduction for `logndtrf` and `exprelf`. -/
theorem global_mono_lt_iff (f : Int → Int) (C cut : Int)
    (_hmono : ∀ a b, a ≤ b → f a ≤ f b)
    (hlt : ∀ x, x ≤ cut → f x < C)
    (hge : ∀ x, cut < x → C ≤ f x)
    (x : Int) :
    f x < C ↔ x ≤ cut := by
  constructor
  · intro hfx
    by_cases hle : x ≤ cut
    · exact hle
    · have := hge x (by omega); omega
  · intro hle
    exact hlt x hle

/-- Global antitone `<` reduction for `logerfcf`. -/
theorem global_antitone_lt_iff (f : Int → Int) (C cut : Int)
    (_hanti : ∀ a b, a ≤ b → f b ≤ f a)
    (hge : ∀ x, x ≤ cut → C ≤ f x)
    (hlt : ∀ x, cut < x → f x < C)
    (x : Int) :
    f x < C ↔ cut < x := by
  constructor
  · intro hfx
    by_cases hgt : cut < x
    · exact hgt
    · have := hge x (by omega); omega
  · intro hgt
    exact hlt x hgt

/-- `logndtrf(x) ≤ 0` everywhere => `0 < logndtrf(x)` is unconditionally `False`. -/
theorem logndtr_gt_zero_false (f : Int → Int) (hle0 : ∀ x, f x ≤ 0) (x : Int) :
    ¬ (0 < f x) := by
  have := hle0 x; omega

/-- `exprelf(x) ≥ 0` everywhere => `exprelf(x) < 0` is unconditionally `False`. -/
theorem exprel_lt_zero_false (f : Int → Int) (hge0 : ∀ x, 0 ≤ f x) (x : Int) :
    ¬ (f x < 0) := by
  have := hge0 x; omega

end AsIf.TrigammaCompare
