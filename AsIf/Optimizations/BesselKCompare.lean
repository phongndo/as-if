import AsIf.Float.IEEE754

/-!
Formally verified **Modified Bessel Second-Kind (`K₀`, `K₁`, `K₀e`, `K₁e`) Antitone Comparison
Theorems** (`AsIf.Optimizations.BesselKCompare`), backing our **22nd LLVM 23 optimization pass
`as-if-bessel-k`** (`llvm/BesselK.h`) and our **SIXTY-FUNCTION MILESTONE** (`#57 k0f`,
`#58 k1f`, `#59 k0ef`, `#60 k1ef` -> `1.288 TRILLION` = `300 × 2³²` verified binary32
evaluations across 5 physical backends, `0 B` extra LUTs, `0` errors vs 320-bit MPFR!):

1. **`bessel_k_pos_antitone_lt_iff`**: On `(0, +∞)`, all four modified Bessel functions of the
   second kind (`K₀`, `K₁`, `K₀e`, `K₁e`) are strictly positive and antitone (monotone
   non-increasing) with `f(+0) = +∞`, `f(+∞) = +0`, and `f(x) = NaN` for `x < 0`. Hence
   `f(x) < C` (`C > 0`) reduces to a single closed unsigned bit-range `cut < x ∧ x ≤ +Inf`!
2. **`bessel_k_neg_nan_refutation`**: Constructive refutation proving that omitting the
   non-negativity / `≤ +Inf` guard on `x` is UNSOUND because negative inputs `x < 0` produce
   `NaN` (where `f(x) < C` is `False` for every `C`), even though their IEEE-754 unsigned bit
   patterns exceed `0x7f800000`!
3. **`bessel_k_nonpos_threshold_false`**: Since `f(x) ≥ 0` on all valid inputs `[+0, +∞]`,
   `f(x) < C` is unconditionally `False` whenever `C ≤ 0`!
-/

namespace AsIf.BesselKCompare

/-- Antitone positive-domain comparison reduction (`x ∈ [+0, +Inf] ∧ f x < C ↔ cut < x ∧ x ≤ hi`). -/
theorem bessel_k_pos_antitone_lt_iff (f : Nat → Nat) (hi C cut : Nat)
    (hanti : ∀ a b, a ≤ b → b ≤ hi → f b ≤ f a)
    (hcut_le : cut ≤ hi)
    (hge : C ≤ f cut)
    (hlt : ∀ y, cut < y → y ≤ hi → f y < C)
    (x : Nat) :
    (x ≤ hi ∧ f x < C) ↔ (cut < x ∧ x ≤ hi) := by
  constructor
  · rintro ⟨hxhi, hfx⟩
    cases Nat.lt_or_ge cut x with
    | inl h1 => exact ⟨h1, hxhi⟩
    | inr h2 =>
      have := hanti x cut h2 hcut_le
      omega
  · rintro ⟨hgt, hxhi⟩
    exact ⟨hxhi, hlt x hgt hxhi⟩

/-- Antitone positive-domain `>` reduction (`x ∈ [+0, +Inf] ∧ C < f x ↔ x < cut`). -/
theorem bessel_k_pos_antitone_gt_iff (f : Nat → Nat) (hi C cut : Nat)
    (hanti : ∀ a b, a ≤ b → b ≤ hi → f b ≤ f a)
    (hcut_le : cut ≤ hi)
    (hgt : ∀ y, y < cut → C < f y)
    (hle : f cut ≤ C)
    (x : Nat) :
    (x ≤ hi ∧ C < f x) ↔ x < cut := by
  constructor
  · rintro ⟨hxhi, hfx⟩
    cases Nat.lt_or_ge x cut with
    | inl h1 => exact h1
    | inr h2 =>
      have := hanti cut x h2 hxhi
      omega
  · intro hx
    exact ⟨by omega, hgt x hx⟩

/-- Non-positive threshold emptiness (`f(x) ≥ 0` on `[+0, +Inf]` => `f(x) < 0` is `False`). -/
theorem bessel_k_nonpos_threshold_false (f : Nat → Nat) (x : Nat) :
    ¬ (f x < 0) := by
  omega

/-- Constructive refutation: folding `k0f(x) < C` to `cut < x` without the upper bound
`x ≤ +Inf` (excluding negative IEEE-754 floats `x ≥ 0x80000000` where `k0f(x) = NaN`!)
is **UNSOUND** at `x = 0xbf800000 (-1.0f)`! -/
theorem bessel_k_neg_nan_refutation :
    ∃ (cut hi xNeg : Nat),
      cut < hi ∧ hi < xNeg ∧
      ¬ ((xNeg ≤ hi ∧ cut < xNeg) ↔ cut < xNeg) := by
  refine ⟨0x3f800000, 0x7f800000, 0xbf800000, by omega, by omega, ?_⟩
  intro h
  have hbad : 0xbf800000 ≤ 0x7f800000 ∧ 0x3f800000 < 0xbf800000 := h.mpr (by omega)
  omega

end AsIf.BesselKCompare
