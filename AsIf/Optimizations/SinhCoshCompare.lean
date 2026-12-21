import AsIf.Optimizations.TanhErfCompare

/-!
Cut lemmas for an even function that rises with `|x|`, such as cosh. A
comparison of the result becomes a comparison of `|x|`.

The function is an arbitrary map on order keys that satisfies the stated
interface. Nothing here defines sinh or cosh.
-/

namespace AsIf.SinhCoshCompare

open AsIf.TanhErfCompare

/-- A nondecreasing function of the magnitude on `[0, M]`, with its cuts for `C`. -/
structure EvenMonotone (gPos : Nat → Nat) (M C : Nat) where
  mono : ∀ a b, a ≤ b → b ≤ M → gPos a ≤ gPos b
  strictCut : Option Nat
  inclCut : Option Nat
  strict_spec : match strictCut with
    | none => ∀ a, a ≤ M → C ≤ gPos a
    | some k => k ≤ M ∧ gPos k < C ∧ (∀ a, k < a → a ≤ M → C ≤ gPos a)
  incl_spec : match inclCut with
    | none => ∀ a, a ≤ M → C < gPos a
    | some k => k ≤ M ∧ gPos k ≤ C ∧ (∀ a, k < a → a ≤ M → C < gPos a)

def even_to_monotone {gPos : Nat → Nat} {M C : Nat} (em : EvenMonotone gPos M C) :
    MonotoneCuts gPos M C where
  strictCut := em.strictCut
  inclCut := em.inclCut
  strict_spec := by
    intro a ha
    have hs := em.strict_spec
    cases hc : em.strictCut with
    | none =>
      rw [hc] at hs
      have hge := hs a ha
      constructor
      · intro hlt; omega
      · intro ⟨_, hnone, _⟩; cases hnone
    | some k =>
      rw [hc] at hs
      obtain ⟨hkM, hgk, hgt⟩ := hs
      constructor
      · intro hlt
        refine ⟨k, rfl, ?_⟩
        by_cases hka : k < a
        · have := hgt a hka ha; omega
        · omega
      · intro ⟨k', hkk, hak⟩
        injection hkk with hkk'; subst hkk'
        have := em.mono a k hak hkM; omega
  incl_spec := by
    intro a ha
    have hs := em.incl_spec
    cases hc : em.inclCut with
    | none =>
      rw [hc] at hs
      have hgt := hs a ha
      constructor
      · intro hle; omega
      · intro ⟨_, hnone, _⟩; cases hnone
    | some k =>
      rw [hc] at hs
      obtain ⟨hkM, hgk, hgt⟩ := hs
      constructor
      · intro hle
        refine ⟨k, rfl, ?_⟩
        by_cases hka : k < a
        · have := hgt a hka ha; omega
        · omega
      · intro ⟨k', hkk, hak⟩
        injection hkk with hkk'; subst hkk'
        have := em.mono a k hak hkM; omega

/-- The five ordered predicates of `gPos (absOrd x)` as tests on `absOrd x`. -/
theorem even_unimodal_all_ordered {gPos absOrd : Nat → Nat} {M C : Nat}
    (em : EvenMonotone gPos M C) (x : Nat) (hx : absOrd x ≤ M) :
    (gPos (absOrd x) < C ↔ match em.strictCut with | none => False | some k => absOrd x ≤ k) ∧
    (gPos (absOrd x) ≤ C ↔ match em.inclCut   with | none => False | some k => absOrd x ≤ k) ∧
    (C < gPos (absOrd x) ↔ match em.inclCut   with | none => True  | some k => k < absOrd x) ∧
    (C ≤ gPos (absOrd x) ↔ match em.strictCut with | none => True  | some k => k < absOrd x) ∧
    (gPos (absOrd x) = C ↔
      (match em.strictCut with | none => True | some k => k < absOrd x) ∧
      (match em.inclCut   with | none => False | some k => absOrd x ≤ k)) := by
  let mc := even_to_monotone em
  exact ⟨monotone_cut_lt_iff mc (absOrd x) hx,
         monotone_cut_le_iff mc (absOrd x) hx,
         monotone_cut_gt_iff mc (absOrd x) hx,
         monotone_cut_ge_iff mc (absOrd x) hx,
         monotone_cut_eq_iff mc (absOrd x) hx⟩

/-- The negations of the four ordered inequalities, which are the unordered
predicates when `x` is not NaN. NaN itself has no key here. -/
theorem even_unimodal_unord_duality {gPos absOrd : Nat → Nat} {M C : Nat}
    (em : EvenMonotone gPos M C) (x : Nat) (hx : absOrd x ≤ M) :
    (¬ (C ≤ gPos (absOrd x)) ↔ ¬ (match em.strictCut with | none => True  | some k => k < absOrd x)) ∧
    (¬ (C < gPos (absOrd x)) ↔ ¬ (match em.inclCut   with | none => True  | some k => k < absOrd x)) ∧
    (¬ (gPos (absOrd x) ≤ C) ↔ ¬ (match em.inclCut   with | none => False | some k => absOrd x ≤ k)) ∧
    (¬ (gPos (absOrd x) < C) ↔ ¬ (match em.strictCut with | none => False | some k => absOrd x ≤ k)) := by
  have ⟨hlt, hle, hgt, hge, _⟩ := even_unimodal_all_ordered em x hx
  exact ⟨not_congr hge, not_congr hgt, not_congr hle, not_congr hlt⟩

end AsIf.SinhCoshCompare
