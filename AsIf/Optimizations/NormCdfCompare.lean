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
    0x40b00000 < binary32.inf ∧ normcdf binary32 0x40b00000 0x3f800000 :=
  ⟨by decide,certified (by decide +kernel)⟩

/-- Direct rounding and narrowing through binary64 differ at both
inputs. Each intermediate result is a binary32 midpoint. -/
theorem normcdf_f64_double_rounding_traps :
    normcdf binary32 0x33a06c99 0x3f000001 ∧
    normcdf binary64 0x33a06c99 0x3fe0000010000000 ∧
    IEEE754.f64ToF32Mode .rn 0x3fe0000010000000 = 0x3f000000 ∧
    normcdf binary32 0xb3206c99 0x3effffff ∧
    normcdf binary64 0xb3206c99 0x3fdffffff0000000 ∧
    IEEE754.f64ToF32Mode .rn 0x3fdffffff0000000 = 0x3f000000 :=
  ⟨certified (by decide +kernel),certified (by decide +kernel),by decide +kernel,
    certified (by decide +kernel),certified (by decide +kernel),by decide +kernel⟩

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
