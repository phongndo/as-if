import AsIf.Optimizations.TanhErfCompare

/-!
Cut lemmas for functions that are monotone on one closed interval and NaN
outside it, such as asin and acos.

The function is an arbitrary map on order keys that satisfies the stated
interface. `none` stands for NaN. The structure fields
assume the domain, the monotonicity and the cuts, and the lemmas derive every
ordered and unordered predicate from them. Nothing here defines asin or acos.
-/

namespace AsIf.AsinAcosCompare

open AsIf.TanhErfCompare

/-- Order key of -1. -/
def ordNeg1 : Nat := 0x40000000
/-- Order key of 1. -/
def ordPos1 : Nat := 0xBF000000

/-- Ordered comparisons of a result with a constant. All are false on NaN. -/
def optOrdLt (v : Option Nat) (C : Nat) : Prop := match v with | none => False | some y => y < C
def optOrdLe (v : Option Nat) (C : Nat) : Prop := match v with | none => False | some y => y ≤ C
def optOrdGt (v : Option Nat) (C : Nat) : Prop := match v with | none => False | some y => C < y
def optOrdGe (v : Option Nat) (C : Nat) : Prop := match v with | none => False | some y => C ≤ y
def optOrdEq (v : Option Nat) (C : Nat) : Prop := match v with | none => False | some y => y = C
def optOrdNe (v : Option Nat) (C : Nat) : Prop := match v with | none => False | some y => y ≠ C
def optOrd   (v : Option Nat) : Prop           := match v with | none => False | some _ => True

/-- Unordered comparisons. All are true on NaN. -/
def optUnordLt (v : Option Nat) (C : Nat) : Prop := ¬ optOrdGe v C
def optUnordLe (v : Option Nat) (C : Nat) : Prop := ¬ optOrdGt v C
def optUnordGt (v : Option Nat) (C : Nat) : Prop := ¬ optOrdLe v C
def optUnordGe (v : Option Nat) (C : Nat) : Prop := ¬ optOrdLt v C
def optUnordEq (v : Option Nat) (C : Nat) : Prop := ¬ optOrdNe v C
def optUnordNe (v : Option Nat) (C : Nat) : Prop := ¬ optOrdEq v C
def optUnord   (v : Option Nat) : Prop           := ¬ optOrd v

/-- A nondecreasing function on `[dLo, dHi]`, NaN elsewhere, with its cuts for
`C`. -/
structure DomainMonotone (f : Nat → Option Nat) (dLo dHi C : Nat) where
  dom_le : dLo ≤ dHi
  defined_iff : ∀ x, (∃ y, f x = some y) ↔ (dLo ≤ x ∧ x ≤ dHi)
  mono : ∀ x1 x2 y1 y2, f x1 = some y1 → f x2 = some y2 → x1 ≤ x2 → y1 ≤ y2
  strictCut : Option Nat
  inclCut : Option Nat
  strict_spec : match strictCut with
    | none => ∀ x y, f x = some y → C ≤ y
    | some k => dLo ≤ k ∧ k ≤ dHi ∧
        (∃ y, f k = some y ∧ y < C) ∧
        (∀ x y, k < x → f x = some y → C ≤ y)
  incl_spec : match inclCut with
    | none => ∀ x y, f x = some y → C < y
    | some k => dLo ≤ k ∧ k ≤ dHi ∧
        (∃ y, f k = some y ∧ y ≤ C) ∧
        (∀ x y, k < x → f x = some y → C < y)

theorem dm_ord_iff {f : Nat → Option Nat} {dLo dHi C : Nat}
    (dm : DomainMonotone f dLo dHi C) (x : Nat) :
    optOrd (f x) ↔ (dLo ≤ x ∧ x ≤ dHi) := by
  unfold optOrd
  cases h : f x with
  | none =>
    simp only [false_iff]
    intro hdom
    obtain ⟨y, hy⟩ := (dm.defined_iff x).mpr hdom
    rw [h] at hy; cases hy
  | some y =>
    simp only [true_iff]
    exact (dm.defined_iff x).mp ⟨y, h⟩

theorem dm_lt_iff {f : Nat → Option Nat} {dLo dHi C : Nat}
    (dm : DomainMonotone f dLo dHi C) (x : Nat) :
    optOrdLt (f x) C ↔ match dm.strictCut with | none => False | some k => dLo ≤ x ∧ x ≤ k := by
  have hs := dm.strict_spec
  unfold optOrdLt
  cases hc : dm.strictCut with
  | none =>
    rw [hc] at hs
    cases h : f x with
    | none => simp
    | some y =>
      have := hs x y h
      simp only [iff_false]; omega
  | some k =>
    rw [hc] at hs
    obtain ⟨hkLo, hkHi, ⟨yk, hfk, hyk⟩, hgt⟩ := hs
    cases h : f x with
    | none =>
      simp only [false_iff]; intro ⟨hlo, hle⟩
      obtain ⟨y, hy⟩ := (dm.defined_iff x).mpr ⟨hlo, Nat.le_trans hle hkHi⟩
      rw [h] at hy; cases hy
    | some y =>
      have ⟨hlo, _⟩ := (dm.defined_iff x).mp ⟨y, h⟩
      constructor
      · intro hlt
        refine ⟨hlo, ?_⟩
        by_cases hkx : k < x
        · have := hgt x y hkx h; dsimp only at hlt; omega
        · omega
      · intro ⟨_, hle⟩
        have hy_le := dm.mono x k y yk h hfk hle
        dsimp only; omega

theorem dm_le_iff {f : Nat → Option Nat} {dLo dHi C : Nat}
    (dm : DomainMonotone f dLo dHi C) (x : Nat) :
    optOrdLe (f x) C ↔ match dm.inclCut with | none => False | some k => dLo ≤ x ∧ x ≤ k := by
  have hs := dm.incl_spec
  unfold optOrdLe
  cases hc : dm.inclCut with
  | none =>
    rw [hc] at hs
    cases h : f x with
    | none => simp
    | some y =>
      have := hs x y h
      simp only [iff_false]; omega
  | some k =>
    rw [hc] at hs
    obtain ⟨hkLo, hkHi, ⟨yk, hfk, hyk⟩, hgt⟩ := hs
    cases h : f x with
    | none =>
      simp only [false_iff]; intro ⟨hlo, hle⟩
      obtain ⟨y, hy⟩ := (dm.defined_iff x).mpr ⟨hlo, Nat.le_trans hle hkHi⟩
      rw [h] at hy; cases hy
    | some y =>
      have ⟨hlo, _⟩ := (dm.defined_iff x).mp ⟨y, h⟩
      constructor
      · intro hleC
        refine ⟨hlo, ?_⟩
        by_cases hkx : k < x
        · have := hgt x y hkx h; dsimp only at hleC; omega
        · omega
      · intro ⟨_, hle⟩
        have hy_le := dm.mono x k y yk h hfk hle
        dsimp only; omega

theorem dm_gt_iff {f : Nat → Option Nat} {dLo dHi C : Nat}
    (dm : DomainMonotone f dLo dHi C) (x : Nat) :
    optOrdGt (f x) C ↔ match dm.inclCut with | none => dLo ≤ x ∧ x ≤ dHi | some k => k < x ∧ x ≤ dHi := by
  have hle := dm_le_iff dm x
  have hord := dm_ord_iff dm x
  unfold optOrdGt optOrdLe optOrd at *
  cases h : f x with
  | none =>
    rw [h] at hle hord
    cases hc : dm.inclCut with
    | none => simp only [false_iff]; intro hd; exact hord.mpr hd
    | some k =>
      have hs := dm.incl_spec; rw [hc] at hs
      obtain ⟨hkLo, _, _, _⟩ := hs
      simp only [false_iff]; intro ⟨hkx, hxHi⟩
      exact hord.mpr ⟨by omega, hxHi⟩
  | some y =>
    rw [h] at hle hord
    have ⟨hlo, hhi⟩ := hord.mp trivial
    cases hc : dm.inclCut with
    | none =>
      rw [hc] at hle
      have hnot : ¬ (y ≤ C) := fun hy => hle.mp hy
      exact ⟨fun _ => ⟨hlo, hhi⟩, fun _ => by omega⟩
    | some k =>
      rw [hc] at hle
      constructor
      · intro hgt
        refine ⟨?_, hhi⟩
        by_cases hkx : k < x
        · exact hkx
        · have := hle.mpr ⟨hlo, by omega⟩; dsimp only at this hgt; omega
      · intro ⟨hkx, _⟩
        dsimp only
        by_cases hyle : y ≤ C
        · have ⟨_, hxk⟩ := hle.mp hyle; omega
        · omega

theorem dm_ge_iff {f : Nat → Option Nat} {dLo dHi C : Nat}
    (dm : DomainMonotone f dLo dHi C) (x : Nat) :
    optOrdGe (f x) C ↔ match dm.strictCut with | none => dLo ≤ x ∧ x ≤ dHi | some k => k < x ∧ x ≤ dHi := by
  have hlt := dm_lt_iff dm x
  have hord := dm_ord_iff dm x
  unfold optOrdGe optOrdLt optOrd at *
  cases h : f x with
  | none =>
    rw [h] at hlt hord
    cases hc : dm.strictCut with
    | none => simp only [false_iff]; intro hd; exact hord.mpr hd
    | some k =>
      have hs := dm.strict_spec; rw [hc] at hs
      obtain ⟨hkLo, _, _, _⟩ := hs
      simp only [false_iff]; intro ⟨hkx, hxHi⟩
      exact hord.mpr ⟨by omega, hxHi⟩
  | some y =>
    rw [h] at hlt hord
    have ⟨hlo, hhi⟩ := hord.mp trivial
    cases hc : dm.strictCut with
    | none =>
      rw [hc] at hlt
      have hnot : ¬ (y < C) := fun hy => hlt.mp hy
      exact ⟨fun _ => ⟨hlo, hhi⟩, fun _ => by omega⟩
    | some k =>
      rw [hc] at hlt
      constructor
      · intro hge
        refine ⟨?_, hhi⟩
        by_cases hkx : k < x
        · exact hkx
        · have := hlt.mpr ⟨hlo, by omega⟩; dsimp only at this hge; omega
      · intro ⟨hkx, _⟩
        dsimp only
        by_cases hylt : y < C
        · have ⟨_, hxk⟩ := hlt.mp hylt; omega
        · omega

theorem dm_eq_iff {f : Nat → Option Nat} {dLo dHi C : Nat}
    (_dm : DomainMonotone f dLo dHi C) (x : Nat) :
    optOrdEq (f x) C ↔ (optOrdGe (f x) C ∧ optOrdLe (f x) C) := by
  unfold optOrdEq optOrdGe optOrdLe
  cases f x with
  | none => simp
  | some y => omega

theorem dm_unord_duality {f : Nat → Option Nat} {dLo dHi C : Nat}
    (dm : DomainMonotone f dLo dHi C) (x : Nat) :
    (optUnordLt (f x) C ↔ ¬ (match dm.strictCut with | none => dLo ≤ x ∧ x ≤ dHi | some k => k < x ∧ x ≤ dHi)) ∧
    (optUnordLe (f x) C ↔ ¬ (match dm.inclCut   with | none => dLo ≤ x ∧ x ≤ dHi | some k => k < x ∧ x ≤ dHi)) ∧
    (optUnordGt (f x) C ↔ ¬ (match dm.inclCut   with | none => False | some k => dLo ≤ x ∧ x ≤ k)) ∧
    (optUnordGe (f x) C ↔ ¬ (match dm.strictCut with | none => False | some k => dLo ≤ x ∧ x ≤ k)) ∧
    (optUnord   (f x)   ↔ ¬ (dLo ≤ x ∧ x ≤ dHi)) :=
  ⟨not_congr (dm_ge_iff dm x),
   not_congr (dm_gt_iff dm x),
   not_congr (dm_le_iff dm x),
   not_congr (dm_lt_iff dm x),
   not_congr (dm_ord_iff dm x)⟩

/-- A nonincreasing function defined exactly from `dLo` to `dHi`, as for `acosf`.
`strictCut` is the first rank with a result below `C`, `inclCut` the first with a
result of at most `C`. -/
structure DomainAntitone (g : Nat → Option Nat) (dLo dHi C : Nat) where
  dom_le : dLo ≤ dHi
  defined_iff : ∀ x, (∃ y, g x = some y) ↔ (dLo ≤ x ∧ x ≤ dHi)
  anti : ∀ x1 x2 y1 y2, g x1 = some y1 → g x2 = some y2 → x1 ≤ x2 → y2 ≤ y1
  strictCut : Option Nat
  inclCut : Option Nat
  strict_spec : match strictCut with
    | none => ∀ x y, g x = some y → C ≤ y
    | some k => dLo ≤ k ∧ k ≤ dHi ∧
        (∃ y, g k = some y ∧ y < C) ∧
        (∀ x y, x < k → g x = some y → C ≤ y)
  incl_spec : match inclCut with
    | none => ∀ x y, g x = some y → C < y
    | some k => dLo ≤ k ∧ k ≤ dHi ∧
        (∃ y, g k = some y ∧ y ≤ C) ∧
        (∀ x y, x < k → g x = some y → C < y)

theorem da_ord_iff {g : Nat → Option Nat} {dLo dHi C : Nat}
    (da : DomainAntitone g dLo dHi C) (x : Nat) :
    optOrd (g x) ↔ (dLo ≤ x ∧ x ≤ dHi) := by
  unfold optOrd
  cases h : g x with
  | none =>
    simp only [false_iff]
    intro hdom
    obtain ⟨y, hy⟩ := (da.defined_iff x).mpr hdom
    rw [h] at hy; cases hy
  | some y =>
    simp only [true_iff]
    exact (da.defined_iff x).mp ⟨y, h⟩

theorem da_lt_iff {g : Nat → Option Nat} {dLo dHi C : Nat}
    (da : DomainAntitone g dLo dHi C) (x : Nat) :
    optOrdLt (g x) C ↔ match da.strictCut with | none => False | some k => k ≤ x ∧ x ≤ dHi := by
  have hs := da.strict_spec
  unfold optOrdLt
  cases hc : da.strictCut with
  | none =>
    rw [hc] at hs
    cases h : g x with
    | none => simp
    | some y => have := hs x y h; simp only [iff_false]; omega
  | some k =>
    rw [hc] at hs
    obtain ⟨hkLo, hkHi, ⟨yk, hgk, hyk⟩, hlt⟩ := hs
    cases h : g x with
    | none =>
      simp only [false_iff]; intro ⟨hge, hhi⟩
      obtain ⟨y, hy⟩ := (da.defined_iff x).mpr ⟨Nat.le_trans hkLo hge, hhi⟩
      rw [h] at hy; cases hy
    | some y =>
      have ⟨_, hhi⟩ := (da.defined_iff x).mp ⟨y, h⟩
      constructor
      · intro hltC
        refine ⟨?_, hhi⟩
        by_cases hxk : x < k
        · have := hlt x y hxk h; dsimp only at hltC; omega
        · omega
      · intro ⟨hge, _⟩
        have hy_le := da.anti k x yk y hgk h hge
        dsimp only; omega

theorem da_le_iff {g : Nat → Option Nat} {dLo dHi C : Nat}
    (da : DomainAntitone g dLo dHi C) (x : Nat) :
    optOrdLe (g x) C ↔ match da.inclCut with | none => False | some k => k ≤ x ∧ x ≤ dHi := by
  have hs := da.incl_spec
  unfold optOrdLe
  cases hc : da.inclCut with
  | none =>
    rw [hc] at hs
    cases h : g x with
    | none => simp
    | some y => have := hs x y h; simp only [iff_false]; omega
  | some k =>
    rw [hc] at hs
    obtain ⟨hkLo, hkHi, ⟨yk, hgk, hyk⟩, hlt⟩ := hs
    cases h : g x with
    | none =>
      simp only [false_iff]; intro ⟨hge, hhi⟩
      obtain ⟨y, hy⟩ := (da.defined_iff x).mpr ⟨Nat.le_trans hkLo hge, hhi⟩
      rw [h] at hy; cases hy
    | some y =>
      have ⟨_, hhi⟩ := (da.defined_iff x).mp ⟨y, h⟩
      constructor
      · intro hleC
        refine ⟨?_, hhi⟩
        by_cases hxk : x < k
        · have := hlt x y hxk h; dsimp only at hleC; omega
        · omega
      · intro ⟨hge, _⟩
        have hy_le := da.anti k x yk y hgk h hge
        dsimp only; omega

theorem da_gt_iff {g : Nat → Option Nat} {dLo dHi C : Nat}
    (da : DomainAntitone g dLo dHi C) (x : Nat) :
    optOrdGt (g x) C ↔ match da.inclCut with | none => dLo ≤ x ∧ x ≤ dHi | some k => dLo ≤ x ∧ x < k := by
  have hle := da_le_iff da x
  have hord := da_ord_iff da x
  unfold optOrdGt optOrdLe optOrd at *
  cases h : g x with
  | none =>
    rw [h] at hle hord
    cases hc : da.inclCut with
    | none => simp only [false_iff]; intro hd; exact hord.mpr hd
    | some k =>
      have hs := da.incl_spec; rw [hc] at hs
      obtain ⟨_, hkHi, _, _⟩ := hs
      simp only [false_iff]; intro ⟨hxLo, hxk⟩
      exact hord.mpr ⟨hxLo, by omega⟩
  | some y =>
    rw [h] at hle hord
    have ⟨hlo, hhi⟩ := hord.mp trivial
    cases hc : da.inclCut with
    | none =>
      rw [hc] at hle
      have hnot : ¬ (y ≤ C) := fun hy => hle.mp hy
      exact ⟨fun _ => ⟨hlo, hhi⟩, fun _ => by omega⟩
    | some k =>
      rw [hc] at hle
      constructor
      · intro hgt
        refine ⟨hlo, ?_⟩
        by_cases hxk : x < k
        · exact hxk
        · have := hle.mpr ⟨by omega, hhi⟩; dsimp only at this hgt; omega
      · intro ⟨_, hxk⟩
        dsimp only
        by_cases hyle : y ≤ C
        · have ⟨hkx, _⟩ := hle.mp hyle; omega
        · omega

theorem da_ge_iff {g : Nat → Option Nat} {dLo dHi C : Nat}
    (da : DomainAntitone g dLo dHi C) (x : Nat) :
    optOrdGe (g x) C ↔ match da.strictCut with | none => dLo ≤ x ∧ x ≤ dHi | some k => dLo ≤ x ∧ x < k := by
  have hlt := da_lt_iff da x
  have hord := da_ord_iff da x
  unfold optOrdGe optOrdLt optOrd at *
  cases h : g x with
  | none =>
    rw [h] at hlt hord
    cases hc : da.strictCut with
    | none => simp only [false_iff]; intro hd; exact hord.mpr hd
    | some k =>
      have hs := da.strict_spec; rw [hc] at hs
      obtain ⟨_, hkHi, _, _⟩ := hs
      simp only [false_iff]; intro ⟨hxLo, hxk⟩
      exact hord.mpr ⟨hxLo, by omega⟩
  | some y =>
    rw [h] at hlt hord
    have ⟨hlo, hhi⟩ := hord.mp trivial
    cases hc : da.strictCut with
    | none =>
      rw [hc] at hlt
      have hnot : ¬ (y < C) := fun hy => hlt.mp hy
      exact ⟨fun _ => ⟨hlo, hhi⟩, fun _ => by omega⟩
    | some k =>
      rw [hc] at hlt
      constructor
      · intro hge
        refine ⟨hlo, ?_⟩
        by_cases hxk : x < k
        · exact hxk
        · have := hlt.mpr ⟨by omega, hhi⟩; dsimp only at this hge; omega
      · intro ⟨_, hxk⟩
        dsimp only
        by_cases hylt : y < C
        · have ⟨hkx, _⟩ := hlt.mp hylt; omega
        · omega

/-- The lower domain test cannot be dropped: the key below `dLo` passes
`x ≤ k` but its result is NaN. -/
theorem asin_unbounded_cut_unsound {f : Nat → Option Nat} {dLo dHi C k : Nat}
    (dm : DomainMonotone f dLo dHi C) (hd : 0 < dLo) (hk : dm.strictCut = some k) :
    ∃ x, x ≤ k ∧ ¬ optOrdLt (f x) C := by
  have hs := dm.strict_spec; rw [hk] at hs
  obtain ⟨hkLo, _, _, _⟩ := hs
  refine ⟨dLo - 1, by omega, ?_⟩
  rw [dm_lt_iff dm (dLo - 1), hk]
  omega

/-- The upper domain test cannot be dropped: the key above `dHi` passes
`k ≤ x` but its result is NaN. -/
theorem acos_unbounded_cut_unsound {g : Nat → Option Nat} {dLo dHi C k : Nat}
    (da : DomainAntitone g dLo dHi C) (hk : da.strictCut = some k) :
    ∃ x, k ≤ x ∧ ¬ optOrdLt (g x) C := by
  have hs := da.strict_spec; rw [hk] at hs
  obtain ⟨_, hkHi, _, _⟩ := hs
  refine ⟨dHi + 1, by omega, ?_⟩
  rw [da_lt_iff da (dHi + 1), hk]
  omega

end AsIf.AsinAcosCompare
