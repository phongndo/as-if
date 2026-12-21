import AsIf.Optimizations.AsinAcosCompare

/-!
Comparisons with ±∞ for a function that has poles at both ends of its domain,
such as atanh, and for a total function without finite overflow, such as asinh.

The function is an arbitrary map on order keys that satisfies the stated
interface. Nothing here defines asinh or atanh.
-/

namespace AsIf.AsinhAtanhCompare

open AsIf.TanhErfCompare AsIf.AsinAcosCompare

/-- A nondecreasing function on `[dLo, dHi]` that is -∞ and +∞ at the ends,
finite between them and NaN elsewhere. -/
structure PoleDomainMonotone (f : Nat → Option Nat) (dLo dHi : Nat) where
  dom_lt : dLo < dHi
  defined_iff : ∀ x, (∃ y, f x = some y) ↔ (dLo ≤ x ∧ x ≤ dHi)
  mono : ∀ x1 x2 y1 y2, f x1 = some y1 → f x2 = some y2 → x1 ≤ x2 → y1 ≤ y2
  pole_lo : f dLo = some 0
  pole_hi : f dHi = some maxOrd
  interior_finite : ∀ x y, dLo < x → x < dHi → f x = some y → 0 < y ∧ y < maxOrd

/-- The result is +∞ only at the upper end. -/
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

/-- The result is -∞ only at the lower end. -/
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

/-- The result is below +∞ on the domain without its upper end. -/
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

/-- The result is above -∞ on the domain without its lower end. -/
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

/-- A total function that keeps finite keys finite is infinite only at the
infinities. -/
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

end AsIf.AsinhAtanhCompare
