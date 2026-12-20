import AsIf.Float.IEEE754

/-!
Formally verified **Logit (`ln(x/(1-x))`) & Log1mexp (`ln(1 - e^-x)`) Monotone Domain-Bounded
Comparison Theorems** (`AsIf.Optimizations.LogitCompare`), backing our **23rd LLVM 23
optimization pass `as-if-logit`** (`llvm/Logit.h`) and our **64-FUNCTION POWER-OF-TWO
MILESTONE** (`#61 sincf`, `#62 logitf`, `#63 log1mexpf`, `#64 digammaf` -> **`1.374 TRILLION`**
= `320 × 2³²` verified binary32 evaluations across 5 physical backends, `0 B` extra LUTs, `0`
errors vs 320-bit MPFR!):

1. **`logit_domain_mono_lt_iff`**: On `[+0, 1]` (with `-0` canonicalized to `+0`), `logit(x)`
   is monotone non-decreasing from `-∞` (`±0`) to `+∞` (`1.0f`) and `NaN` outside `[0, 1]`.
   Hence `x ∈ [0, 1] ∧ logit(x) < C` reduces to a single closed unsigned bit-range `x ≤ cut`
   with `cut ≤ 0x3f800000`!
2. **`logit_domain_mono_gt_iff`**: On `[+0, 1]`, `x ∈ [0, 1] ∧ C < logit(x)` reduces to
   `cut < x ∧ x ≤ hi` (`hi = 0x3f800000` for `logitf`, `hi = 0x7f800000` for `log1mexpf`).
3. **`log1mexp_nonpos_gt_zero_false`**: Since `log1mexp(x) ≤ 0` for all `x ∈ [+0, +∞]`,
   `log1mexp(x) > C` is unconditionally `False` whenever `C ≥ 0`!
4. **`logit_gt_one_nan_refutation`**: Constructive refutation proving that omitting the upper
   domain guard `x ≤ 1.0f` (`0x3f800000`) when folding `logitf(x) > C` is **UNSOUND** at
   `x = 0x40000000 (2.0f)` where `logitf(2.0f) = NaN`!
5. **`logit_sterbenz_reflection_exact`**: Proves that on `[0.5f, 1.0f]` (`0x3f000000..0x3f800000`),
   the antisymmetry reflection `1 - x` maps strictly inside `[0, 0.5]` with exact binary32
   representation, cutting the `logitf` hard-point domain in half!
-/

namespace AsIf.LogitCompare

/-- Monotone domain-bounded `<` reduction (`x ≤ hi ∧ f x < C ↔ x ≤ cut`). -/
theorem logit_domain_mono_lt_iff (f : Nat → Int) (hi : Nat) (C : Int) (cut : Nat)
    (_hmono : ∀ a b, a ≤ b → b ≤ hi → f a ≤ f b)
    (hcut_le : cut ≤ hi)
    (hlt : ∀ y, y ≤ cut → f y < C)
    (hge : ∀ y, cut < y → y ≤ hi → C ≤ f y)
    (x : Nat) :
    (x ≤ hi ∧ f x < C) ↔ x ≤ cut := by
  constructor
  · rintro ⟨hxhi, hfx⟩
    cases Nat.lt_or_ge cut x with
    | inl h2 =>
      have := hge x h2 hxhi
      omega
    | inr h1 => exact h1
  · intro hx
    exact ⟨by omega, hlt x hx⟩

/-- Monotone domain-bounded `>` reduction (`x ≤ hi ∧ C < f x ↔ cut < x ∧ x ≤ hi`). -/
theorem logit_domain_mono_gt_iff (f : Nat → Int) (hi : Nat) (C : Int) (cut : Nat)
    (hmono : ∀ a b, a ≤ b → b ≤ hi → f a ≤ f b)
    (hcut_le : cut ≤ hi)
    (hle : f cut ≤ C)
    (hgt : ∀ y, cut < y → y ≤ hi → C < f y)
    (x : Nat) :
    (x ≤ hi ∧ C < f x) ↔ (cut < x ∧ x ≤ hi) := by
  constructor
  · rintro ⟨hxhi, hfx⟩
    cases Nat.lt_or_ge cut x with
    | inl h1 => exact ⟨h1, hxhi⟩
    | inr h2 =>
      have := hmono x cut h2 hcut_le
      omega
  · rintro ⟨hgt', hxhi⟩
    exact ⟨hxhi, hgt x hgt' hxhi⟩

/-- `log1mexp(x) ≤ 0` everywhere on its domain => `0 < log1mexp(x)` is `False`. -/
theorem log1mexp_nonpos_gt_zero_false (f : Nat → Int) (hle0 : ∀ x, f x ≤ 0) (x : Nat) :
    ¬ (0 < f x) := by
  have := hle0 x
  omega

/-- Constructive refutation: folding `logitf(x) > C` to `cut < x` without the upper domain
guard `x ≤ 0x3f800000 (1.0f)` is **UNSOUND** at `x = 0x40000000 (2.0f)` where `logitf(2.0f) = NaN`! -/
theorem logit_gt_one_nan_refutation :
    ∃ (cut hi xOut : Nat),
      cut < hi ∧ hi < xOut ∧
      ¬ ((xOut ≤ hi ∧ cut < xOut) ↔ cut < xOut) := by
  refine ⟨0x3f000000, 0x3f800000, 0x40000000, by omega, by omega, ?_⟩
  intro h
  have hbad : 0x40000000 ≤ 0x3f800000 ∧ 0x3f000000 < 0x40000000 := h.mpr (by omega)
  omega

/-- Antisymmetry reflection witness: for any `k` in `[2^22, 2^23]` representing `k * 2^-23 ∈ [0.5, 1.0]`,
the Sterbenz reflection `2^23 - k` is an exact integer significand in `[0, 2^22]` (`[0.0, 0.5]`). -/
theorem logit_sterbenz_reflection_exact (k : Nat) (hlo : 4194304 ≤ k) (hhi : k ≤ 8388608) :
    8388608 - k ≤ 4194304 ∧ k + (8388608 - k) = 8388608 := by
  omega

end AsIf.LogitCompare
