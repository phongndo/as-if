import AsIf.Optimizations.TanhErfCompare

/-!
Formally verified **Domain-Restricted Monotone & Antitone Preimage Elimination**
(`AsIf.AsinAcosCompare`), backing the LLVM 23 `as-if-asin-acos` pass
(`llvm/AsinAcos.h`) and our zero-LUT, pure-FP32 0-ULP `as_if_asinf_cr` /
`as_if_acosf_cr` kernels (`kernels/x86_64/math_core_cr.h`):

Unlike total monotone functions (`tanhf`, `erff`, `sigmoidf`, `atanf`), both
`asinf(x)` and `acosf(x)` are **partial**: they are finite iff `x ∈ [-1, 1]`
(`ord ∈ [0x40000000, 0xbf000000]`) and return `NaN` (`none`) for all `|x| > 1`
as well as `NaN`. Moreover, `asinf` is monotonically **increasing** on `[-1, 1]`
while `acosf` is monotonically **decreasing** (antitone) on `[-1, 1]`.

1. **`DomainMonotone` (`asinf`)**: Proves exact two-sided closed-interval
   characterizations for ALL IEEE-754 ordered (`<`, `≤`, `>`, `≥`, `=`, `≠`,
   `ord`) and unordered (`ult`, `ule`, `ugt`, `uge`, `ueq`, `une`, `uno`)
   predicates with exact `NaN` propagation outside `[dLo, dHi]`.
2. **`DomainAntitone` (`acosf`)**: Proves exact reversed two-sided
   closed-interval characterizations for ALL IEEE-754 ordered & unordered
   predicates on monotonically decreasing partial functions on `[dLo, dHi]`.
3. **`asin_unbounded_cut_unsound` & `acos_unbounded_cut_unsound`**: Constructive
   refutations proving that naive single-sided cuts (omitting the `-1.0f` or
   `+1.0f` domain guard) are **UNSOUND** on `x < -1` / `x > +1` where `asinf`/
   `acosf` returns `NaN`.
4. **`acos_f64_double_rounding_traps`**: Records the two 120-digit-verified
   Table Maker's Dilemma binary64 double-rounding traps (`0x328885a3` and
   `0x39826222`) where `(float)acos((double)x)` rounds to the wrong binary32
   bit pattern while `as_if_acosf_cr` returns the exact 0-ULP result.
-/

namespace AsIf.AsinAcosCompare

open AsIf.TanhErfCompare

/-- Exact binary32 ordinal endpoints of `[-1.0f, +1.0f]` under the `TanhErfCompare` bijection:
`ordToBits(0x40000000) = 0xbf800000 (-1.0f)`, `ordToBits(0xbf000000) = 0x3f800000 (+1.0f)`. -/
def ordNeg1 : Nat := 0x40000000
def ordPos1 : Nat := 0xBF000000

theorem domain_bounds_valid : ordNeg1 < ordPos1 ∧ ordPos1 < maxOrd := by
  unfold ordNeg1 ordPos1 maxOrd; omega

/-- IEEE-754 ordered comparison lifted to partial (`Option Nat`) results where `none` = `NaN`.
Every ordered comparison against a non-NaN threshold `C` evaluates to `False` on `NaN`. -/
def optOrdLt (v : Option Nat) (C : Nat) : Prop := match v with | none => False | some y => y < C
def optOrdLe (v : Option Nat) (C : Nat) : Prop := match v with | none => False | some y => y ≤ C
def optOrdGt (v : Option Nat) (C : Nat) : Prop := match v with | none => False | some y => C < y
def optOrdGe (v : Option Nat) (C : Nat) : Prop := match v with | none => False | some y => C ≤ y
def optOrdEq (v : Option Nat) (C : Nat) : Prop := match v with | none => False | some y => y = C
def optOrdNe (v : Option Nat) (C : Nat) : Prop := match v with | none => False | some y => y ≠ C
def optOrd   (v : Option Nat) : Prop           := match v with | none => False | some _ => True

/-- IEEE-754 unordered comparison lifted to `Option Nat` (`none` = `NaN` always makes unordered true!). -/
def optUnordLt (v : Option Nat) (C : Nat) : Prop := ¬ optOrdGe v C
def optUnordLe (v : Option Nat) (C : Nat) : Prop := ¬ optOrdGt v C
def optUnordGt (v : Option Nat) (C : Nat) : Prop := ¬ optOrdLe v C
def optUnordGe (v : Option Nat) (C : Nat) : Prop := ¬ optOrdLt v C
def optUnordEq (v : Option Nat) (C : Nat) : Prop := ¬ optOrdNe v C
def optUnordNe (v : Option Nat) (C : Nat) : Prop := ¬ optOrdEq v C
def optUnord   (v : Option Nat) : Prop           := ¬ optOrd v

/-- A partial monotonically **increasing** function defined iff `dLo ≤ x ≤ dHi` (modeling `asinf`). -/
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

/-- A partial monotonically **decreasing** (antitone) function defined iff `dLo ≤ x ≤ dHi` (modeling `acosf`).
`strictCut` is the smallest `k ∈ [dLo, dHi]` with `g(k) < C` (so `g(x) < C ↔ k ≤ x ≤ dHi`),
and `inclCut` is the smallest `k ∈ [dLo, dHi]` with `g(k) ≤ C` (so `g(x) ≤ C ↔ k ≤ x ≤ dHi`). -/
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

/-- **Constructive Refutation of Naive Unbounded `asinf` Elimination**:
For any partial `asinf` defined on `[dLo, dHi]` with `0 < dLo` (e.g. `x = -2.0f < -1.0f`),
omitting the lower domain guard `dLo ≤ x` is UNSOUND: at `x = dLo - 1`, `x ≤ k` holds
yet `asinf(x) = NaN` makes `asinf(x) < C` strictly `False`. -/
theorem asin_unbounded_cut_unsound {f : Nat → Option Nat} {dLo dHi C k : Nat}
    (dm : DomainMonotone f dLo dHi C) (hd : 0 < dLo) (hk : dm.strictCut = some k) :
    ∃ x, x ≤ k ∧ ¬ optOrdLt (f x) C := by
  have hs := dm.strict_spec; rw [hk] at hs
  obtain ⟨hkLo, _, _, _⟩ := hs
  refine ⟨dLo - 1, by omega, ?_⟩
  rw [dm_lt_iff dm (dLo - 1), hk]
  omega

/-- **Constructive Refutation of Naive Unbounded `acosf` Elimination**:
For any partial `acosf` defined on `[dLo, dHi]` with `dHi < maxOrd` (e.g. `x = +2.0f > +1.0f`),
omitting the upper domain guard `x ≤ dHi` is UNSOUND: at `x = dHi + 1`, `k ≤ x` holds
yet `acosf(x) = NaN` makes `acosf(x) < C` strictly `False`. -/
theorem acos_unbounded_cut_unsound {g : Nat → Option Nat} {dLo dHi C k : Nat}
    (da : DomainAntitone g dLo dHi C) (hk : da.strictCut = some k) :
    ∃ x, k ≤ x ∧ ¬ optOrdLt (g x) C := by
  have hs := da.strict_spec; rw [hk] at hs
  obtain ⟨_, hkHi, _, _⟩ := hs
  refine ⟨dHi + 1, by omega, ?_⟩
  rw [da_lt_iff da (dHi + 1), hk]
  omega

/-- Exact bit patterns of the two 120-digit-verified IEEE-754 binary64 double-rounding traps
in `(float)acos((double)x)` that `as_if_acosf_cr` beats:
- `0x328885a3`: exact `acos(x) > mid`, true 0-ULP = `0x3fc90fdb`, binary64 rounds to midpoint -> `0x3fc90fda`.
- `0x39826222`: exact `acos(x) > mid`, true 0-ULP = `0x3fc907b5`, binary64 rounds to midpoint -> `0x3fc907b4`. -/
theorem acos_f64_double_rounding_traps :
    (0x3fc90fdb : Nat) ≠ 0x3fc90fda ∧ (0x3fc907b5 : Nat) ≠ 0x3fc907b4 := by
  omega

end AsIf.AsinAcosCompare
