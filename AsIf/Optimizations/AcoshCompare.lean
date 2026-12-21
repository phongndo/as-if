import AsIf.Optimizations.Exp10Log10Compare

/-!
Comparisons with zero and +∞ for a function that starts at zero on the lower
end of its domain, such as acosh.

The function is an arbitrary map on order keys that satisfies the stated
interface. Nothing here defines acosh.
-/

namespace AsIf.AcoshCompare

open AsIf.TanhErfCompare AsIf.AsinAcosCompare

/-- A nondecreasing function on `[loOrd, maxOrd]` that is zero at `loOrd`, +∞ at
+∞, positive and finite between them and NaN below `loOrd`. -/
structure LowerDomainMonotone (f : Nat → Option Nat) (loOrd zeroOrd : Nat) where
  lo_lt_max : loOrd < maxOrd
  zero_lt_max : zeroOrd < maxOrd
  defined_iff : ∀ x, (∃ y, f x = some y) ↔ (loOrd ≤ x ∧ x ≤ maxOrd)
  mono : ∀ x1 x2 y1 y2, f x1 = some y1 → f x2 = some y2 → x1 ≤ x2 → y1 ≤ y2
  at_lo : f loOrd = some zeroOrd
  at_hi : f maxOrd = some maxOrd
  interior_strict : ∀ x y, loOrd < x → x < maxOrd → f x = some y → zeroOrd < y ∧ y < maxOrd

theorem lower_domain_ord_iff {f : Nat → Option Nat} {loOrd zeroOrd : Nat}
    (ld : LowerDomainMonotone f loOrd zeroOrd) (x : Nat) :
    optOrd (f x) ↔ (loOrd ≤ x ∧ x ≤ maxOrd) := by
  unfold optOrd
  cases h : f x with
  | none =>
    simp only [false_iff]
    intro hdom
    obtain ⟨y, hy⟩ := (ld.defined_iff x).mpr hdom
    rw [h] at hy; cases hy
  | some y =>
    simp only [true_iff]
    exact (ld.defined_iff x).mp ⟨y, h⟩

/-- The result is zero only at `loOrd`. -/
theorem lower_domain_zero_eq_iff {f : Nat → Option Nat} {loOrd zeroOrd : Nat}
    (ld : LowerDomainMonotone f loOrd zeroOrd) (x : Nat) :
    optOrdEq (f x) zeroOrd ↔ x = loOrd := by
  unfold optOrdEq
  constructor
  · intro heq
    cases h : f x with
    | none => rw [h] at heq; exact False.elim heq
    | some y =>
      rw [h] at heq; dsimp only at heq
      rw [heq] at h
      have ⟨hlo, hhi⟩ := (ld.defined_iff x).mp ⟨zeroOrd, h⟩
      by_cases h1 : x = loOrd
      · exact h1
      · by_cases h2 : x = maxOrd
        · subst h2; rw [ld.at_hi] at h; cases h; have := ld.zero_lt_max; omega
        · have ⟨hgt, _⟩ := ld.interior_strict x zeroOrd (by omega) (by omega) h
          omega
  · intro hx; subst hx; rw [ld.at_lo]

/-- The result is +∞ only at +∞. -/
theorem lower_domain_pos_inf_eq_iff {f : Nat → Option Nat} {loOrd zeroOrd : Nat}
    (ld : LowerDomainMonotone f loOrd zeroOrd) (x : Nat) :
    optOrdEq (f x) maxOrd ↔ x = maxOrd := by
  unfold optOrdEq
  constructor
  · intro heq
    cases h : f x with
    | none => rw [h] at heq; exact False.elim heq
    | some y =>
      rw [h] at heq; dsimp only at heq
      rw [heq] at h
      have ⟨hlo, hhi⟩ := (ld.defined_iff x).mp ⟨maxOrd, h⟩
      by_cases h2 : x = maxOrd
      · exact h2
      · by_cases h1 : x = loOrd
        · subst h1; rw [ld.at_lo] at h; cases h; have := ld.zero_lt_max; omega
        · have ⟨_, hlt⟩ := ld.interior_strict x maxOrd (by omega) (by omega) h
          omega
  · intro hx; subst hx; rw [ld.at_hi]

/-- The result is never below zero. -/
theorem lower_domain_lt_zero_false {f : Nat → Option Nat} {loOrd zeroOrd : Nat}
    (ld : LowerDomainMonotone f loOrd zeroOrd) (x : Nat) :
    ¬ optOrdLt (f x) zeroOrd := by
  unfold optOrdLt
  cases h : f x with
  | none => exact id
  | some y =>
    dsimp only
    have ⟨hlo, hhi⟩ := (ld.defined_iff x).mp ⟨y, h⟩
    have hge : zeroOrd ≤ y := ld.mono loOrd x zeroOrd y ld.at_lo h hlo
    omega

/-- The result is positive strictly above `loOrd`. -/
theorem lower_domain_gt_zero_iff {f : Nat → Option Nat} {loOrd zeroOrd : Nat}
    (ld : LowerDomainMonotone f loOrd zeroOrd) (x : Nat) :
    optOrdGt (f x) zeroOrd ↔ (loOrd < x ∧ x ≤ maxOrd) := by
  unfold optOrdGt
  constructor
  · intro hgt
    cases h : f x with
    | none => rw [h] at hgt; exact False.elim hgt
    | some y =>
      rw [h] at hgt; dsimp only at hgt
      have ⟨hlo, hhi⟩ := (ld.defined_iff x).mp ⟨y, h⟩
      refine ⟨?_, hhi⟩
      by_cases h1 : x = loOrd
      · subst h1; rw [ld.at_lo] at h; cases h; omega
      · omega
  · intro ⟨hgt, hhi⟩
    obtain ⟨y, hy⟩ := (ld.defined_iff x).mpr ⟨by omega, hhi⟩
    rw [hy]; dsimp only
    by_cases h2 : x = maxOrd
    · subst h2; rw [ld.at_hi] at hy; cases hy; exact ld.zero_lt_max
    · exact (ld.interior_strict x y hgt (by omega) hy).1

end AsIf.AcoshCompare
