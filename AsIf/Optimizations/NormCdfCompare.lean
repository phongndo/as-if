import AsIf.Optimizations.TanhErfCompare
import AsIf.Optimizations.Gaussian

/-!
A conditional antitone cut lemma and concrete nearest-even rounding
results from rational approximants. The cut lemma leaves the antitone
hypothesis and identification of a least ordinal to its caller.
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

open Format Gaussian

/-- A finite input maps to one. No hypothesis of saturation is used. -/
theorem normcdf_saturation_plateau_refutation :
    0x40b00000 < binary32.inf ∧ rounded binary32 .cdf 0x40b00000 0x3f800000 :=
  ⟨by decide,certified (by decide +kernel)⟩

/-- Direct rounding and narrowing through binary64 differ at both
inputs. Each intermediate result is a binary32 midpoint. -/
theorem normcdf_f64_double_rounding_traps :
    rounded binary32 .cdf 0x33a06c99 0x3f000001 ∧
    rounded binary64 .cdf 0x33a06c99 0x3fe0000010000000 ∧
    IEEE754.f64ToF32Mode .rn 0x3fe0000010000000 = 0x3f000000 ∧
    rounded binary32 .cdf 0xb3206c99 0x3effffff ∧
    rounded binary64 .cdf 0xb3206c99 0x3fdffffff0000000 ∧
    IEEE754.f64ToF32Mode .rn 0x3fdffffff0000000 = 0x3f000000 :=
  ⟨certified (by decide +kernel),certified (by decide +kernel),by decide +kernel,
    certified (by decide +kernel),certified (by decide +kernel),by decide +kernel⟩

/-- At −10, a finite input, the result is above the nearest-even
overflow boundary. -/
theorem erfcx_overflow_plateau_refutation :
    0x41200000 < binary32.inf ∧ rounded binary32 .erfcx 0xc1200000 binary32.inf :=
  ⟨by decide,atPrecision (k := 256) (by decide +kernel)⟩

theorem erfcx_f64_double_rounding_trap :
    rounded binary32 .erfcx 0x4a4ecf8b 0x3432c90d ∧
    rounded binary64 .erfcx 0x4a4ecf8b 0x3e865921b0000000 ∧
    IEEE754.f64ToF32Mode .rn 0x3e865921b0000000 = 0x3432c90e :=
  ⟨atPrecision (k := 96) (by decide +kernel),atPrecision (k := 96) (by decide +kernel),
    by decide +kernel⟩

end AsIf.NormCdfCompare
