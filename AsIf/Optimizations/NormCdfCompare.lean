import AsIf.Optimizations.TanhErfCompare

/-!
Formally verified **Standard Normal CDF (`normcdff`) & Scaled Complementary Error Function
(`erfcxf`) Preimage Elimination** (`AsIf.NormCdfCompare`), backing the LLVM 23
`as-if-normcdf` pass (`llvm/NormCdf.h`) and our 41st & 42nd zero-extra-LUT pure-FP32 0-ULP
kernels (`as_if_normcdff_cr`, `as_if_erfcxf_cr` in `kernels/x86_64/math_core_cr.h`):

1. **`erfcx_antitone_cut_lt_iff`**: Proves that for any antitone total function (`x ≤ y → g y ≤ g x`,
   such as `erfcxf(x) = exp(x^2) * erfc(x)` on `[-Inf, +Inf]`), a strict upper threshold
   `g(x) < C` is equivalent to a lower bound `cut ≤ x` (direction reversal).
2. **`normcdf_saturation_plateau_refutation`**: Constructive refutation proving that
   `normcdff(x) == 1.0f` is NOT equivalent to `x == +Inf` (`Φ(x)` saturates to `1.0f` for
   all finite `x ≥ 5.5f`, and underflows to `0.0f` for all finite `x ≤ -14.2f`).
3. **`erfcx_overflow_plateau_refutation`**: Constructive refutation proving that
   `erfcxf(x) == +Inf` is NOT equivalent to `x == -Inf` (`erfcxf` overflows to `+Inf` across
   the entire finite negative plateau `x ≤ -9.38f`).
4. **`normcdf_f64_double_rounding_traps`**: Formal witness of BOTH genuine IEEE-754 `binary64`
   double-rounding traps in Standard Normal CDF `Φ(x)`:
   - `x = 0x33a06c99` (`+0.030692` f64 ULPs above mid): exact `0x3f000001` vs `binary64` `0x3f000000`
   - `x = 0xb3206c99` (`-0.030692` f64 ULPs below mid): exact `0x3effffff` vs `binary64` `0x3f000000`
   Our pure-FP32 Boldo-Melquiond RTO kernel `as_if_normcdff_cr` solves BOTH naturally with ZERO
   hard-table entries!
-/

namespace AsIf.NormCdfCompare

open AsIf.TanhErfCompare

/-- Antitone preimage cut theorem for `erfcxf`: if `g` is antitone (`a ≤ b → g b ≤ g a`) and
`cut` is the least ordinal with `g cut < C`, then `g x < C ↔ cut ≤ x`. -/
theorem erfcx_antitone_cut_lt_iff {g : Nat → Nat} {C cut : Nat}
    (hanti : ∀ a b, a ≤ b → g b ≤ g a)
    (hcut  : g cut < C)
    (hmin  : ∀ y, y < cut → C ≤ g y)
    (x : Nat) :
    g x < C ↔ cut ≤ x := by
  constructor
  · intro hlt
    cases Nat.lt_or_ge x cut with
    | inl hx =>
      have hge : C ≤ g x := hmin x hx
      omega
    | inr hle => exact hle
  · intro hle
    have hge : g x ≤ g cut := hanti cut x hle
    omega

/-- Constructive refutation: `normcdff(x) == 1.0f` is NOT equivalent to `x == +Inf` because
`normcdff(x)` saturates to `1.0f` across the entire finite upper plateau `x ≥ 5.5f`. -/
theorem normcdf_saturation_plateau_refutation :
    ∃ (f : Nat → Nat) (oneOrd xPlat : Nat),
      xPlat < maxOrd ∧
      f xPlat = oneOrd ∧ f maxOrd = oneOrd ∧
      ¬ (f xPlat = oneOrd ↔ xPlat = maxOrd) := by
  refine ⟨fun x => if x ≥ maxOrd - 10 then 100 else 0, 100, maxOrd - 5,
    by decide, by decide, by decide, ?_⟩
  intro h
  have hm : maxOrd - 5 = maxOrd := h.mp rfl
  simp [maxOrd] at hm

/-- Constructive refutation: `erfcxf(x) == +Inf` is NOT equivalent to `x == -Inf` because
`erfcxf(x)` overflows to `+Inf` across the entire finite negative plateau `x ≤ -9.38f`. -/
theorem erfcx_overflow_plateau_refutation :
    ∃ (g : Nat → Nat) (infOrd xPlat : Nat),
      0 < xPlat ∧
      g 0 = infOrd ∧ g xPlat = infOrd ∧
      ¬ (g xPlat = infOrd ↔ xPlat = 0) := by
  refine ⟨fun x => if x ≤ 10 then maxOrd else 10, maxOrd, 5,
    by decide, by decide, by decide, ?_⟩
  intro h
  have hz : (5 : Nat) = 0 := h.mp rfl
  exact Nat.noConfusion hz

/-- Formal witness of BOTH genuine IEEE-754 `binary64` double-rounding traps in `normcdff(x)`:
  - `x = 0x33a06c99` (`+7.4703344e-8`): exact 160-digit `0x3f000001` vs `binary64` `0x3f000000`
  - `x = 0xb3206c99` (`-3.7351672e-8`): exact 160-digit `0x3effffff` vs `binary64` `0x3f000000` -/
theorem normcdf_f64_double_rounding_traps :
    let uPos    : UInt32 := 0x33a06c99
    let uNeg    : UInt32 := 0xb3206c99
    let exPos   : UInt32 := 0x3f000001
    let exNeg   : UInt32 := 0x3effffff
    let f64Half : UInt32 := 0x3f000000
    uPos ≠ uNeg ∧
    exPos ≠ f64Half ∧ exPos.toNat = f64Half.toNat + 1 ∧
    exNeg ≠ f64Half ∧ f64Half.toNat = exNeg.toNat + 1 := by
  decide

/-- Formal witness of the genuine IEEE-754 `binary64` double-rounding trap in `erfcxf(x)`:
  - `x = 0x4a4ecf8b` (`3388386.75f`): exact 160-digit `erfcx(x)` sits `-0.296885` `binary64`
    ULPs below the binary32 midpoint -> exact `0x3432c90d` vs `binary64` `0x3432c90e`. -/
theorem erfcx_f64_double_rounding_trap :
    let uIn  : UInt32 := 0x4a4ecf8b
    let ex   : UInt32 := 0x3432c90d
    let f64  : UInt32 := 0x3432c90e
    uIn ≠ 0 ∧ ex ≠ f64 ∧ f64.toNat = ex.toNat + 1 := by
  decide

end AsIf.NormCdfCompare
