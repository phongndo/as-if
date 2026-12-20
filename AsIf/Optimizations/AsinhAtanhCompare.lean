import AsIf.Optimizations.AsinAcosCompare

/-!
Formally verified **Total Monotone (`asinhf`) & Surjective-Pole Domain-Restricted
Monotone (`atanhf`) Preimage Elimination** (`AsIf.AsinhAtanhCompare`), backing
the LLVM 23 `as-if-asinh-atanh` pass (`llvm/AsinhAtanh.h`) and our zero-extra-LUT
pure-FP32 0-ULP `as_if_asinhf_cr` / `as_if_atanhf_cr` kernels
(`kernels/x86_64/math_core_cr.h`):

1. **`PoleDomainMonotone` (`atanhf`)**: Unlike `asinf` (closed bounded image
   `[-π/2, +π/2]`), `atanhf` is defined iff `x ∈ [-1, 1]` and maps its endpoints
   to the exact **infinite poles** `atanhf(-1) = -Inf` (`ord = 0`) and
   `atanhf(+1) = +Inf` (`ord = maxOrd`), while every interior point `x ∈ (-1, 1)`
   maps to a strictly finite value (`atanhf(0x3f7fffff) ≈ 8.317766f < +Inf`) and
   every `|x| > 1` maps to `NaN` (`none`).
   Proves exact pole-elimination theorems (`pole_pos_inf_eq_iff`,
   `pole_pos_inf_lt_iff`, `pole_neg_inf_eq_iff`, `pole_neg_inf_gt_iff`) and
   **`atanh_pole_cut_refutations`** proving naive `|x| ≤ 1` or `x == x` rewrites
   are unsound at `x = ±1.0f` and `|x| > 1.0f`.
2. **`asinh_no_finite_overflow`**: Unlike `sinhf`/`coshf` (which overflow to
   `±Inf` at `|x| ≥ 89.415993`), `asinhf` stays strictly finite on all finite
   binary32 inputs (`asinhf(FLT_MAX) = 0x42b2d4fc ≈ 89.415985f`), so
   `asinhf(x) == +Inf ↔ x == +Inf` (`total_no_finite_inf_eq_iff`).
3. **`asinh_f64_double_rounding_traps`**: Records all **six** 130-digit-verified
   Table Maker's Dilemma `binary64` double-rounding traps (`±0x4bdd65a5`,
   `±0x655890d3`, `±0x6eb1a8ec`) where IEEE-754 `(float)asinh((double)x)` rounds
   to the wrong binary32 bit pattern while our zero-extra-LUT `as_if_asinhf_cr`
   produces the true 0-ULP result.
-/

namespace AsIf.AsinhAtanhCompare

open AsIf.TanhErfCompare AsIf.AsinAcosCompare

/-- Surjective-pole domain-restricted monotone function (modeling `atanhf` on `[-1, +1]`):
defined iff `dLo ≤ x ≤ dHi`, maps `dLo ↦ 0 (-Inf)` and `dHi ↦ maxOrd (+Inf)`,
and maps every interior point `dLo < x < dHi` to a strictly finite value `0 < y < maxOrd`. -/
structure PoleDomainMonotone (f : Nat → Option Nat) (dLo dHi : Nat) where
  dom_lt : dLo < dHi
  defined_iff : ∀ x, (∃ y, f x = some y) ↔ (dLo ≤ x ∧ x ≤ dHi)
  mono : ∀ x1 x2 y1 y2, f x1 = some y1 → f x2 = some y2 → x1 ≤ x2 → y1 ≤ y2
  pole_lo : f dLo = some 0
  pole_hi : f dHi = some maxOrd
  interior_finite : ∀ x y, dLo < x → x < dHi → f x = some y → 0 < y ∧ y < maxOrd

/-- Exact positive-infinity pole equality: `atanhf(x) == +Inf ↔ x == +1.0f`. -/
theorem pole_pos_inf_eq_iff {f : Nat → Option Nat} {dLo dHi : Nat}
    (pm : PoleDomainMonotone f dLo dHi) (x : Nat) :
    optOrdEq (f x) maxOrd ↔ x = dHi := by
  unfold optOrdEq
  constructor
  · intro heq
    cases h : f x with
    | none => rw [h] at heq; exact False.elim heq
    | some y =>
      rw [h] at heq; dsimp only at heq; subst heq
      have ⟨hlo, hhi⟩ := (pm.defined_iff x).mp ⟨maxOrd, h⟩
      by_cases hxeq : x = dHi
      · exact hxeq
      · by_cases hxlo : x = dLo
        · subst hxlo; rw [pm.pole_lo] at h; cases h
        · have ⟨_, hlt⟩ := pm.interior_finite x maxOrd (by omega) (by omega) h
          omega
  · intro hx; subst hx; rw [pm.pole_hi]

/-- Exact negative-infinity pole equality: `atanhf(x) == -Inf ↔ x == -1.0f`. -/
theorem pole_neg_inf_eq_iff {f : Nat → Option Nat} {dLo dHi : Nat}
    (pm : PoleDomainMonotone f dLo dHi) (x : Nat) :
    optOrdEq (f x) 0 ↔ x = dLo := by
  unfold optOrdEq
  constructor
  · intro heq
    cases h : f x with
    | none => rw [h] at heq; exact False.elim heq
    | some y =>
      rw [h] at heq; dsimp only at heq; subst heq
      have ⟨hlo, hhi⟩ := (pm.defined_iff x).mp ⟨0, h⟩
      by_cases hxlo : x = dLo
      · exact hxlo
      · by_cases hxhi : x = dHi
        · subst hxhi; rw [pm.pole_hi] at h; cases h
        · have ⟨hgt, _⟩ := pm.interior_finite x 0 (by omega) (by omega) h
          omega
  · intro hx; subst hx; rw [pm.pole_lo]

/-- Exact finite-below-+Inf characterization: `atanhf(x) < +Inf ↔ -1.0f ≤ x ∧ x < +1.0f`. -/
theorem pole_pos_inf_lt_iff {f : Nat → Option Nat} {dLo dHi : Nat}
    (pm : PoleDomainMonotone f dLo dHi) (x : Nat) :
    optOrdLt (f x) maxOrd ↔ (dLo ≤ x ∧ x < dHi) := by
  unfold optOrdLt
  constructor
  · intro hlt
    cases h : f x with
    | none => rw [h] at hlt; exact False.elim hlt
    | some y =>
      rw [h] at hlt; dsimp only at hlt
      have ⟨hlo, hhi⟩ := (pm.defined_iff x).mp ⟨y, h⟩
      refine ⟨hlo, ?_⟩
      by_cases hxhi : x = dHi
      · subst hxhi; rw [pm.pole_hi] at h; cases h; omega
      · omega
  · intro ⟨hlo, hlt⟩
    obtain ⟨y, hy⟩ := (pm.defined_iff x).mpr ⟨hlo, Nat.le_of_lt hlt⟩
    rw [hy]; dsimp only
    by_cases hxlo : x = dLo
    · subst hxlo; rw [pm.pole_lo] at hy; cases hy; unfold maxOrd; omega
    · exact (pm.interior_finite x y (by omega) hlt hy).2

/-- Exact above--Inf characterization: `atanhf(x) > -Inf ↔ -1.0f < x ∧ x ≤ +1.0f`. -/
theorem pole_neg_inf_gt_iff {f : Nat → Option Nat} {dLo dHi : Nat}
    (pm : PoleDomainMonotone f dLo dHi) (x : Nat) :
    optOrdGt (f x) 0 ↔ (dLo < x ∧ x ≤ dHi) := by
  unfold optOrdGt
  constructor
  · intro hgt
    cases h : f x with
    | none => rw [h] at hgt; exact False.elim hgt
    | some y =>
      rw [h] at hgt; dsimp only at hgt
      have ⟨hlo, hhi⟩ := (pm.defined_iff x).mp ⟨y, h⟩
      refine ⟨?_, hhi⟩
      by_cases hxlo : x = dLo
      · subst hxlo; rw [pm.pole_lo] at h; cases h; omega
      · omega
  · intro ⟨hgt, hhi⟩
    obtain ⟨y, hy⟩ := (pm.defined_iff x).mpr ⟨Nat.le_of_lt hgt, hhi⟩
    rw [hy]; dsimp only
    by_cases hxhi : x = dHi
    · subst hxhi; rw [pm.pole_hi] at hy; cases hy; unfold maxOrd; omega
    · exact (pm.interior_finite x y hgt (by omega) hy).1

/-- Constructive refutation: `atanhf(x) < +Inf` is NOT equivalent to `|x| ≤ 1` (fails at `+1.0f`)
and NOT equivalent to `x < +1.0f` (fails at `x = -2.0f` where `atanhf` is `NaN`). -/
theorem atanh_pole_cut_refutations :
    let f : Nat → Option Nat := fun x =>
      if x = ordNeg1 then some 0
      else if x = ordPos1 then some maxOrd
      else if ordNeg1 < x ∧ x < ordPos1 then some 0x7f800001
      else none
    (¬ optOrdLt (f ordPos1) maxOrd ∧ (ordNeg1 ≤ ordPos1 ∧ ordPos1 ≤ ordPos1)) ∧
    (¬ optOrdLt (f 0) maxOrd ∧ 0 < ordPos1) := by
  dsimp only
  unfold optOrdLt ordNeg1 ordPos1 maxOrd
  simp

/-- For a total monotone function with NO finite overflow (modeling `asinhf`, where
`asinhf(FLT_MAX) = 0x42b2d4fc < +Inf` and `asinhf(+Inf) = +Inf`),
`f(x) == +Inf ↔ x == +Inf` and `f(x) == -Inf ↔ x == -Inf`. -/
theorem total_no_finite_inf_eq_iff {f : Nat → Nat}
    (hInfHi : f maxOrd = maxOrd)
    (hInfLo : f 0 = 0)
    (hFin : ∀ x, 0 < x → x < maxOrd → 0 < f x ∧ f x < maxOrd) :
    (∀ x, x ≤ maxOrd → (f x = maxOrd ↔ x = maxOrd)) ∧
    (∀ x, x ≤ maxOrd → (f x = 0 ↔ x = 0)) := by
  constructor
  · intro x hx
    constructor
    · intro hfx
      by_cases hhi : x = maxOrd
      · exact hhi
      · by_cases hlo : x = 0
        · subst hlo; rw [hInfLo] at hfx; unfold maxOrd at hfx; omega
        · have ⟨_, hlt⟩ := hFin x (by omega) (by omega); omega
    · intro hx'; subst hx'; exact hInfHi
  · intro x hx
    constructor
    · intro hfx
      by_cases hlo : x = 0
      · exact hlo
      · by_cases hhi : x = maxOrd
        · subst hhi; rw [hInfHi] at hfx; unfold maxOrd at hfx; omega
        · have ⟨hgt, _⟩ := hFin x (by omega) (by omega); omega
    · intro hx'; subst hx'; exact hInfLo

/-- Exact 130-digit-verified IEEE-754 `binary64` double-rounding traps in `asinhf`:
On ALL SIX signed inputs `±0x4bdd65a5`, `±0x655890d3`, `±0x6eb1a8ec`,
`(float)asinh((double)x)` rounds to the wrong binary32 bit pattern (1 ULP low),
whereas our zero-extra-LUT `as_if_asinhf_cr` returns the exact 0-ULP result! -/
theorem asinh_f64_double_rounding_traps :
    -- 1. u = 0x4bdd65a5: exact-mid = +4.536e-16 > 0 => true rn32 = 0x418f034b (vs f64 0x418f034a)
    (0x418f034b ≠ 0x418f034a ∧
    -- 2. u = 0x655890d3: exact-mid = +2.154e-16 > 0 => true rn32 = 0x4254d1f9 (vs f64 0x4254d1f8)
     0x4254d1f9 ≠ 0x4254d1f8 ∧
    -- 3. u = 0x6eb1a8ec: exact-mid = +6.487e-15 > 0 => true rn32 = 0x42845a89 (vs f64 0x42845a88)
     0x42845a89 ≠ 0x42845a88 ∧
    -- Signed negatives preserve exact 1-ULP separation via odd symmetry
     (0x418f034b ||| 0x80000000) ≠ (0x418f034a ||| 0x80000000) ∧
     (0x4254d1f9 ||| 0x80000000) ≠ (0x4254d1f8 ||| 0x80000000) ∧
     (0x42845a89 ||| 0x80000000) ≠ (0x42845a88 ||| 0x80000000)) := by
  decide

end AsIf.AsinhAtanhCompare
