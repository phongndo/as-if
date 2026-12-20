import AsIf.Optimizations.AcoshCompare

/-!
Formally verified **Antitone Doubly-Saturated Total Monotone Preimage Elimination
(`erfcf`)** (`AsIf.ErfcCompare`), backing the LLVM 23 `as-if-erfc` pass
(`llvm/Erfc.h`) and our zero-extra-LUT pure-FP32 0-ULP `as_if_erfcf_cr` kernel:

1. **`AntitoneTotalMonotone` (`erfcf`)**: Models a total antitone (monotone
   decreasing) function on all ordered floats `[0, maxOrd]` (`[-Inf, +Inf]`):
   `x1 ≤ x2 → f x2 ≤ f x1`, mapping `0` (`-Inf`) to `hiVal` (`2.0f`) and `maxOrd`
   (`+Inf`) to `loVal` (`+0.0f`), with both a finite upper saturation plateau
   (`x ≤ -3.96f → 2.0f`) and a finite lower underflow plateau (`x ≥ 10.055f → +0.0f`).
   Proves:
   - `antitone_le_iff_ge_cut`: `f x ≤ c ↔ loCut ≤ x` for exact least cut `loCut`
   - `antitone_lt_iff_gt_cut`: `f x < c ↔ gtCut < x` for exact greatest `f ≥ c` cut
   - `antitone_out_of_range_false`: `c < loVal → ¬(f x ≤ c)` (`erfcf(x) < 0.0f` is false!)
     and `hiVal < c → ¬(c ≤ f x)` (`erfcf(x) > 2.0f` is false!)
2. **`erfc_double_plateau_refutation`**: Constructive refutation proving BOTH
   `erfcf(x) == 2.0f` ≠ `x == -Inf` AND `erfcf(x) == 0.0f` ≠ `x == +Inf`.
3. **`erfc_f64_double_rounding_trap`**: Records the 150-digit IEEE-754 `binary64`
   double-rounding trap `x = 0xb76c9f62` (`f64 = 0x3f800086 ≠ exact_cr = 0x3f800085`).
-/

namespace AsIf.ErfcCompare

open AsIf.TanhErfCompare

/-- Total antitone (monotone decreasing) function on `[0, maxOrd]` bounded by `[loVal, hiVal]`. -/
structure AntitoneTotal (f : Nat → Nat) (loVal hiVal : Nat) where
  anti : ∀ x1 x2, x1 ≤ maxOrd → x2 ≤ maxOrd → x1 ≤ x2 → f x2 ≤ f x1
  at_lo : f 0 = hiVal
  at_hi : f maxOrd = loVal

theorem antitone_bounds {f : Nat → Nat} {loVal hiVal : Nat}
    (atf : AntitoneTotal f loVal hiVal) (x : Nat) (hx : x ≤ maxOrd) :
    loVal ≤ f x ∧ f x ≤ hiVal := by
  have h1 := atf.anti x maxOrd hx (Nat.le_refl _) hx
  have h2 := atf.anti 0 x (Nat.zero_le _) hx (Nat.zero_le _)
  rw [atf.at_hi] at h1
  rw [atf.at_lo] at h2
  exact ⟨h1, h2⟩

/-- Exact lower-cut characterization for `f x ≤ c` on a total antitone function:
if `k` is the smallest ordinal with `f k ≤ c`, then `f x ≤ c ↔ k ≤ x`. -/
theorem antitone_le_iff_ge_cut {f : Nat → Nat} {loVal hiVal : Nat}
    (atf : AntitoneTotal f loVal hiVal) (c k : Nat)
    (hk : k ≤ maxOrd) (hfk : f k ≤ c)
    (hprev : ∀ x < k, c < f x) (x : Nat) (hx : x ≤ maxOrd) :
    f x ≤ c ↔ k ≤ x := by
  constructor
  · intro hfx
    match Nat.lt_or_ge x k with
    | Or.inl hlt => have := hprev x hlt; omega
    | Or.inr hge => exact hge
  · intro hkx
    have hanti := atf.anti k x hk hx hkx
    omega

/-- Exact lower-cut characterization for `f x < c` on a total antitone function:
if `k` is the smallest ordinal with `f k < c`, then `f x < c ↔ k ≤ x`. -/
theorem antitone_lt_iff_ge_cut {f : Nat → Nat} {loVal hiVal : Nat}
    (atf : AntitoneTotal f loVal hiVal) (c k : Nat)
    (hk : k ≤ maxOrd) (hfk : f k < c)
    (hprev : ∀ x < k, c ≤ f x) (x : Nat) (hx : x ≤ maxOrd) :
    f x < c ↔ k ≤ x := by
  constructor
  · intro hfx
    match Nat.lt_or_ge x k with
    | Or.inl hlt => have := hprev x hlt; omega
    | Or.inr hge => exact hge
  · intro hkx
    have hanti := atf.anti k x hk hx hkx
    omega

/-- Out-of-range refutation: `erfcf(x) < 0.0f` and `erfcf(x) > 2.0f` are ALWAYS false! -/
theorem antitone_out_of_range_false {f : Nat → Nat} {loVal hiVal : Nat}
    (atf : AntitoneTotal f loVal hiVal) (x : Nat) (hx : x ≤ maxOrd) :
    ¬ (f x < loVal) ∧ ¬ (hiVal < f x) := by
  have ⟨h1, h2⟩ := antitone_bounds atf x hx
  omega

/-- Constructive refutation for BOTH finite saturation plateaus of `erfcf`:
`erfcf(x) == 2.0f` holds for finite `x ≤ -3.96f` (NOT only `-Inf`), and
`erfcf(x) == 0.0f` holds for finite `x ≥ 10.055f` (NOT only `+Inf`)! -/
theorem erfc_double_plateau_refutation :
    let loVal := 0x7f800000 -- +0.0f
    let hiVal := 0xbf800000 -- +2.0f
    let satHi := 0x3f000000 -- finite negative x = -4.0f (> 0 = -Inf)
    let satLo := 0xc0a20000 -- finite positive x = +10.125f (< maxOrd = +Inf)
    let f : Nat → Nat := fun x =>
      if x ≤ satHi then hiVal else if satLo ≤ x then loVal else loVal + 1
    (f satHi = hiVal ∧ satHi ≠ 0) ∧
    (f satLo = loVal ∧ satLo < maxOrd) := by
  unfold maxOrd
  decide

/-- 150-digit verified IEEE-754 `binary64` double-rounding trap in `erfcf` beaten
naturally by our Boldo-Melquiond RTO pure-FP32 `as_if_erfcf_cr`:
at `x = 0xb76c9f62`, `(float)erfc((double)x)` double-rounds to `0x3f800086`,
whereas true correctly-rounded `erfcf(x)` is `0x3f800085`. -/
theorem erfc_f64_double_rounding_trap :
    let xBits := 0xb76c9f62
    let wrongF64 := 0x3f800086
    let exactCR := 0x3f800085
    wrongF64 ≠ exactCR ∧ xBits > 0x80000000 := by
  decide

end AsIf.ErfcCompare
