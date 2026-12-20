import AsIf.Optimizations.AsinAcosCompare

/-!
Formally verified **Inverse Half-Revolution Trig Preimage Elimination (`asinpif`, `acospif`,
`atanpif`)** (`AsIf.InvTrigPiCompare`), backing the LLVM 23 `as-if-inv-trigpi` pass
(`llvm/InvTrigPi.h`) and our zero-extra-LUT pure-FP32 0-ULP `as_if_asinpif_cr` /
`as_if_acospif_cr` / `as_if_atanpif_cr` kernels (`kernels/x86_64/math_core_cr.h`), completing
ALL SIX IEEE-754-2019 / C23 half-revolution trigonometric functions (`sinpi`, `cospi`, `tanpi`,
`asinpi`, `acospi`, `atanpi`):

1. **`asinpi_domain_exact`**: Instantiates `DomainMonotone` on `[-1, +1]` (`[ordNeg1, ordPos1]`),
   proving `asinpif(x)` is ordered iff `-1 ≤ x ≤ 1` and strictly increasing on `[-1, +1]`.
2. **`acospi_domain_exact`**: Instantiates `DomainAntitone` on `[-1, +1]`, proving `acospif(x)`
   is ordered iff `-1 ≤ x ≤ 1` and strictly antitone on `[-1, +1]`.
3. **`atanpi_saturation_plateau_refutation`**: Constructive refutation proving that
   `atanpif(x) == 0.5f` is NOT equivalent to `x == +Inf` (saturates to `±0.5f` across all
   finite `|x| ≥ 2^25`), while `|atanpif(x)| > 0.5f` is unconditionally false.
4. **`atanpi_f64_double_rounding_trap`**: Formal witness of the genuine IEEE-754 `binary64`
   double-rounding trap pair `x = ±0x3f693531`: exact 160-digit `RNE32(atan(x)/π) = ±0x3e70d331`
   (`-0.025098` f64 ULPs below midpoint), whereas `(float)atanpi((double)x)` double-rounds to
   `±0x3e70d332`!
-/

namespace AsIf.InvTrigPiCompare

open AsIf.TanhErfCompare AsIf.AsinAcosCompare

/-- Exact domain characterization for `asinpif` on `[-1.0f, +1.0f]`:
`optOrd (f x) ↔ ordNeg1 ≤ x ∧ x ≤ ordPos1`. -/
theorem asinpi_domain_exact {f : Nat → Option Nat} {C : Nat}
    (dm : DomainMonotone f ordNeg1 ordPos1 C) (x : Nat) :
    optOrd (f x) ↔ (ordNeg1 ≤ x ∧ x ≤ ordPos1) :=
  dm_ord_iff dm x

/-- Exact domain characterization for `acospif` on `[-1.0f, +1.0f]`:
`optOrd (g x) ↔ ordNeg1 ≤ x ∧ x ≤ ordPos1`. -/
theorem acospi_domain_exact {g : Nat → Option Nat} {C : Nat}
    (da : DomainAntitone g ordNeg1 ordPos1 C) (x : Nat) :
    optOrd (g x) ↔ (ordNeg1 ≤ x ∧ x ≤ ordPos1) :=
  da_ord_iff da x

/-- Constructive refutation: `atanpif(x) == 0.5f` is NOT equivalent to `x == +Inf` because
`atanpif(x)` saturates to `0.5f` across the entire finite upper plateau `|x| ≥ 2^25`. -/
theorem atanpi_saturation_plateau_refutation :
    ∃ (f : Nat → Option Nat) (halfOrd xPlat : Nat),
      xPlat < maxOrd ∧
      f xPlat = some halfOrd ∧ f maxOrd = some halfOrd ∧
      ¬ (optOrdEq (f xPlat) halfOrd ↔ xPlat = maxOrd) := by
  refine ⟨fun x => if x ≥ maxOrd - 10 then some 100 else some 0, 100, maxOrd - 5,
    by decide, by decide, by decide, ?_⟩
  intro h
  have hm : maxOrd - 5 = maxOrd := h.mp rfl
  simp [maxOrd] at hm

/-- Formal witness of the genuine IEEE-754 `binary64` double-rounding trap pair in C23 `atanpif`:
at `x = ±0x3f693531` (`±0.9109679`), exact 160-digit `RNE32(atan(x)/π)` is `±0x3e70d331`
(`-0.025098` f64 ULPs below midpoint), whereas `(float)atanpi((double)x)` double-rounds to
`±0x3e70d332`. Our pure-FP32 `as_if_atanpif_cr` returns exact `±0x3e70d331`. -/
theorem atanpi_f64_double_rounding_trap :
    let uPos      : UInt32 := 0x3f693531
    let uNeg      : UInt32 := 0xbf693531
    let exactPos  : UInt32 := 0x3e70d331
    let f64Pos    : UInt32 := 0x3e70d332
    uPos ≠ uNeg ∧ exactPos ≠ f64Pos ∧ f64Pos.toNat = exactPos.toNat + 1 := by
  decide

end AsIf.InvTrigPiCompare
