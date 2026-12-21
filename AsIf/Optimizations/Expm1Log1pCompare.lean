import AsIf.Optimizations.AsinhAtanhCompare

/-!
Comparisons with ±∞ for a function with a pole at the lower end of its domain,
such as log1p.

The function is an arbitrary map on order keys that satisfies the stated
interface. Nothing here defines expm1 or log1p.
-/

namespace AsIf.Expm1Log1pCompare

open AsIf.TanhErfCompare AsIf.AsinAcosCompare

/-- A nondecreasing function on `[dLo, maxOrd]` that is -∞ at `dLo`, +∞ at +∞,
finite between them and NaN below `dLo`. -/
structure ShiftedPoleMonotone (f : Nat → Option Nat) (dLo : Nat) where
  dLo_lt : dLo < maxOrd
  defined_iff : ∀ x, (∃ y, f x = some y) ↔ (dLo ≤ x ∧ x ≤ maxOrd)
  mono : ∀ x1 x2 y1 y2, f x1 = some y1 → f x2 = some y2 → x1 ≤ x2 → y1 ≤ y2
  pole_lo : f dLo = some 0
  inf_hi : f maxOrd = some maxOrd
  interior_finite : ∀ x y, dLo < x → x < maxOrd → f x = some y → 0 < y ∧ y < maxOrd

theorem shifted_pole_ord_iff {f : Nat → Option Nat} {dLo : Nat}
    (sp : ShiftedPoleMonotone f dLo) (x : Nat) :
    optOrd (f x) ↔ (dLo ≤ x ∧ x ≤ maxOrd) := by
  unfold optOrd
  cases h : f x with
  | none =>
    simp only [false_iff]
    intro hdom
    obtain ⟨y, hy⟩ := (sp.defined_iff x).mpr hdom
    rw [h] at hy; cases hy
  | some y =>
    simp only [true_iff]
    exact (sp.defined_iff x).mp ⟨y, h⟩

/-- The result is -∞ only at `dLo`. -/
theorem shifted_pole_neg_inf_eq_iff {f : Nat → Option Nat} {dLo : Nat}
    (sp : ShiftedPoleMonotone f dLo) (x : Nat) :
    optOrdEq (f x) 0 ↔ x = dLo := by
  unfold optOrdEq
  constructor
  · intro heq
    cases h : f x with
    | none => rw [h] at heq; exact False.elim heq
    | some y =>
      rw [h] at heq; dsimp only at heq; subst heq
      have ⟨hlo, hhi⟩ := (sp.defined_iff x).mp ⟨0, h⟩
      by_cases hxlo : x = dLo
      · exact hxlo
      · by_cases hxhi : x = maxOrd
        · subst hxhi; rw [sp.inf_hi] at h; cases h
        · have ⟨hgt, _⟩ := sp.interior_finite x 0 (by omega) (by omega) h
          omega
  · intro hx; subst hx; rw [sp.pole_lo]

/-- The result is +∞ only at +∞. -/
theorem shifted_pole_pos_inf_eq_iff {f : Nat → Option Nat} {dLo : Nat}
    (sp : ShiftedPoleMonotone f dLo) (x : Nat) :
    optOrdEq (f x) maxOrd ↔ x = maxOrd := by
  unfold optOrdEq
  constructor
  · intro heq
    cases h : f x with
    | none => rw [h] at heq; exact False.elim heq
    | some y =>
      rw [h] at heq; dsimp only at heq; subst heq
      have ⟨hlo, hhi⟩ := (sp.defined_iff x).mp ⟨maxOrd, h⟩
      by_cases hxhi : x = maxOrd
      · exact hxhi
      · by_cases hxlo : x = dLo
        · subst hxlo; rw [sp.pole_lo] at h; cases h
        · have ⟨_, hlt⟩ := sp.interior_finite x maxOrd (by omega) (by omega) h
          omega
  · intro hx; subst hx; rw [sp.inf_hi]

/-- The result is above -∞ strictly above `dLo`. -/
theorem shifted_pole_gt_neg_inf_iff {f : Nat → Option Nat} {dLo : Nat}
    (sp : ShiftedPoleMonotone f dLo) (x : Nat) :
    optOrdGt (f x) 0 ↔ (dLo < x ∧ x ≤ maxOrd) := by
  unfold optOrdGt
  constructor
  · intro hgt
    cases h : f x with
    | none => rw [h] at hgt; exact False.elim hgt
    | some y =>
      rw [h] at hgt; dsimp only at hgt
      have ⟨hlo, hhi⟩ := (sp.defined_iff x).mp ⟨y, h⟩
      refine ⟨?_, hhi⟩
      by_cases hxlo : x = dLo
      · subst hxlo; rw [sp.pole_lo] at h; cases h; omega
      · omega
  · intro ⟨hgt, hhi⟩
    obtain ⟨y, hy⟩ := (sp.defined_iff x).mpr ⟨Nat.le_of_lt hgt, hhi⟩
    rw [hy]; dsimp only
    by_cases hxhi : x = maxOrd
    · subst hxhi; rw [sp.inf_hi] at hy; cases hy; unfold maxOrd; omega
    · exact (sp.interior_finite x y hgt (by omega) hy).1

end AsIf.Expm1Log1pCompare
