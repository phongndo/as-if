import AsIf.Optimizations.Expm1Log1pCompare

/-!
Comparisons with ±∞ for a function whose pole covers both signed zeros, such
as log10.

The function is an arbitrary map on order keys that satisfies the stated
interface. It gives -0 and +0 separate adjacent keys, unlike `ordToBits`,
which merges them. Nothing here defines exp10 or log10.
-/

namespace AsIf.Exp10Log10Compare

open AsIf.TanhErfCompare AsIf.AsinAcosCompare

/-- A nondecreasing function that is -∞ at the keys `zNeg` and `zNeg + 1`,
+∞ at +∞, finite between them and NaN below `zNeg`. -/
structure SignedZeroPoleMonotone (f : Nat → Option Nat) (zNeg : Nat) where
  zPos_lt : zNeg + 1 < maxOrd
  defined_iff : ∀ x, (∃ y, f x = some y) ↔ (zNeg ≤ x ∧ x ≤ maxOrd)
  mono : ∀ x1 x2 y1 y2, f x1 = some y1 → f x2 = some y2 → x1 ≤ x2 → y1 ≤ y2
  pole_neg_zero : f zNeg = some 0
  pole_pos_zero : f (zNeg + 1) = some 0
  inf_hi : f maxOrd = some maxOrd
  interior_finite : ∀ x y, zNeg + 1 < x → x < maxOrd → f x = some y → 0 < y ∧ y < maxOrd

theorem signed_zero_pole_ord_iff {f : Nat → Option Nat} {zNeg : Nat}
    (sp : SignedZeroPoleMonotone f zNeg) (x : Nat) :
    optOrd (f x) ↔ (zNeg ≤ x ∧ x ≤ maxOrd) := by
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

/-- The result is -∞ only at the two zeros. -/
theorem signed_zero_pole_neg_inf_eq_iff {f : Nat → Option Nat} {zNeg : Nat}
    (sp : SignedZeroPoleMonotone f zNeg) (x : Nat) :
    optOrdEq (f x) 0 ↔ (x = zNeg ∨ x = zNeg + 1) := by
  unfold optOrdEq
  constructor
  · intro heq
    cases h : f x with
    | none => rw [h] at heq; exact False.elim heq
    | some y =>
      rw [h] at heq; dsimp only at heq; subst heq
      have ⟨hlo, hhi⟩ := (sp.defined_iff x).mp ⟨0, h⟩
      by_cases h1 : x = zNeg
      · exact Or.inl h1
      · by_cases h2 : x = zNeg + 1
        · exact Or.inr h2
        · by_cases h3 : x = maxOrd
          · subst h3; rw [sp.inf_hi] at h; cases h
          · have ⟨hgt, _⟩ := sp.interior_finite x 0 (by omega) (by omega) h
            omega
  · rintro (rfl | rfl)
    · rw [sp.pole_neg_zero]
    · rw [sp.pole_pos_zero]

/-- The result is +∞ only at +∞. -/
theorem signed_zero_pole_pos_inf_eq_iff {f : Nat → Option Nat} {zNeg : Nat}
    (sp : SignedZeroPoleMonotone f zNeg) (x : Nat) :
    optOrdEq (f x) maxOrd ↔ x = maxOrd := by
  unfold optOrdEq
  constructor
  · intro heq
    cases h : f x with
    | none => rw [h] at heq; exact False.elim heq
    | some y =>
      rw [h] at heq; dsimp only at heq; subst heq
      have ⟨hlo, hhi⟩ := (sp.defined_iff x).mp ⟨maxOrd, h⟩
      by_cases hhi' : x = maxOrd
      · exact hhi'
      · by_cases h1 : x = zNeg
        · subst h1; rw [sp.pole_neg_zero] at h; cases h
        · by_cases h2 : x = zNeg + 1
          · subst h2; rw [sp.pole_pos_zero] at h; cases h
          · have ⟨_, hlt⟩ := sp.interior_finite x maxOrd (by omega) (by omega) h
            omega
  · intro hx; subst hx; rw [sp.inf_hi]

/-- The result is above -∞ strictly above both zeros. -/
theorem signed_zero_pole_gt_neg_inf_iff {f : Nat → Option Nat} {zNeg : Nat}
    (sp : SignedZeroPoleMonotone f zNeg) (x : Nat) :
    optOrdGt (f x) 0 ↔ (zNeg + 1 < x ∧ x ≤ maxOrd) := by
  unfold optOrdGt
  constructor
  · intro hgt
    cases h : f x with
    | none => rw [h] at hgt; exact False.elim hgt
    | some y =>
      rw [h] at hgt; dsimp only at hgt
      have ⟨hlo, hhi⟩ := (sp.defined_iff x).mp ⟨y, h⟩
      refine ⟨?_, hhi⟩
      by_cases h1 : x = zNeg
      · subst h1; rw [sp.pole_neg_zero] at h; cases h; omega
      · by_cases h2 : x = zNeg + 1
        · subst h2; rw [sp.pole_pos_zero] at h; cases h; omega
        · omega
  · intro ⟨hgt, hhi⟩
    obtain ⟨y, hy⟩ := (sp.defined_iff x).mpr ⟨by omega, hhi⟩
    rw [hy]; dsimp only
    by_cases hxhi : x = maxOrd
    · subst hxhi; rw [sp.inf_hi] at hy; cases hy; unfold maxOrd; omega
    · exact (sp.interior_finite x y hgt (by omega) hy).1

end AsIf.Exp10Log10Compare
