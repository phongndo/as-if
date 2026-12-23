import AsIf.MathCore.Exp10m1Link
import AsIf.MathCore.Exp10m1Runs
import AsIf.MathCore.AlgTools
import AsIf.MathCore.Expm1Branch
import AsIf.MathCore.Exp2m1Branch

/-! The branches of `as_if_exp10m1f_cr`, and the ranges of its patches and spans. -/

namespace AsIf.Exp10m1
open MathCore Real32 EFT EFT.Lane Grid Hyp Power

theorem unfolded (x : W) : as_if_exp10m1f_cr x = body x (outcome x) := by
  unfold as_if_exp10m1f_cr body outcome Power.tiny Power.split Power.near far Power.ending Power.less core
    Power.small whole prod
  rfl

theorem tests (x : W) :
    BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = decide (0x7f800000 < x.toNat % 2^31) ∧
    (x &&& 0x7fffffff#32 == 0#32) = decide (x.toNat % 2^31 = 0) ∧
    ((x &&& 0x80000000#32 != 0) && BitVec.ule 0x41000000#32 (x &&& 0x7fffffff#32)) =
      decide (2^31 ≤ x.toNat ∧ 0x41000000 ≤ x.toNat % 2^31) ∧
    ((!(x &&& 0x80000000#32 != 0)) && BitVec.ule 0x421a209b#32 (x &&& 0x7fffffff#32)) =
      decide (x.toNat < 2^31 ∧ 0x421a209b ≤ x.toNat % 2^31) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [BitVec.ult, mag_eq]; rfl
  · rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← mag_eq]
    exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  · rw [Alg.sign_test, BitVec.ule, mag_eq, Bool.decide_and]; rfl
  · rw [Alg.sign_test, BitVec.ule, mag_eq, Bool.decide_and]
    by_cases h : 2^31 ≤ x.toNat
    · rw [decide_eq_true h, decide_eq_false (show ¬ x.toNat < 2^31 by omega)]; rfl
    · rw [decide_eq_false h, decide_eq_true (show x.toNat < 2^31 by omega)]; rfl

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) : as_if_exp10m1f_cr x = fadd x x := by
  rw [unfolded, body, (tests x).1, decide_eq_true h, cond_t]

theorem of_zero {x : W} (h : x.toNat % 2^31 = 0) : as_if_exp10m1f_cr x = x := by
  obtain ⟨c1, c2, -⟩ := tests x
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_true h, cond_t]

/-- `x ≤ -8`, `-inf` included: the result is -1. -/
theorem of_low {x : W} (h1 : 2^31 ≤ x.toNat) (h2 : 0x41000000 ≤ x.toNat % 2^31) (h3 : x.toNat % 2^31 ≤ 0x7f800000) :
    as_if_exp10m1f_cr x = 0xbf800000#32 := by
  obtain ⟨c1, c2, c3, -⟩ := tests x
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_false (by omega), cond_f, c3,
    decide_eq_true ⟨h1, h2⟩, cond_t]
  decide +kernel

/-- `x ≥ 0x421a209b` (about 38.53), `+inf` included: overflow. -/
theorem of_high {x : W} (h1 : x.toNat < 2^31) (h2 : 0x421a209b ≤ x.toNat % 2^31) (h3 : x.toNat % 2^31 ≤ 0x7f800000) :
    as_if_exp10m1f_cr x = 0x7f800000#32 := by
  obtain ⟨c1, c2, c3, c4⟩ := tests x
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_false (by omega), cond_f, c3,
    decide_eq_false (by omega), cond_f, c4, decide_eq_true ⟨h1, h2⟩, cond_t]

/-- The branch for ordinary inputs, the table excluded. -/
theorem ordinary {x : W} (h0 : x.toNat % 2^31 ≠ 0) (h1 : x.toNat % 2^31 ≤ 0x7f800000)
    (h2 : 2^31 ≤ x.toNat → x.toNat % 2^31 < 0x41000000) (h3 : x.toNat < 2^31 → x.toNat % 2^31 < 0x421a209b)
    (soft : x ∉ hardWords) : as_if_exp10m1f_cr x = outcome x := by
  obtain ⟨c1, c2, c3, c4⟩ := tests x
  have none := Alg.table_none (t := ASIF_HARD_EXP10M1) 32 soft (by decide +kernel)
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_false h0, cond_f, c3,
    decide_eq_false (by omega), cond_f, c4, decide_eq_false (by omega), cond_f, none]
  exact Bool.cond_self _ (outcome x)

theorem outcome_tiny {x : W} (h : x.toNat % 2^31 < 0x25000000) : outcome x = tiny ln10 x := by
  unfold outcome; rw [BitVec.ult, mag_eq, decide_eq_true (by exact h), cond_t]

theorem outcome_near {x : W} (h1 : 0x25000000 ≤ x.toNat % 2^31) (h2 : x.toNat % 2^31 ≤ 0x3e000000) :
    outcome x = near ln10 x := by
  unfold outcome
  rw [BitVec.ult, mag_eq, decide_eq_false (by change ¬ _ < 0x25000000; omega), cond_f, Exp2m1.mag_ule,
    decide_eq_true (by change _ ≤ 0x3e000000; omega), cond_t]

theorem outcome_far {x : W} (h : 0x3e000000 < x.toNat % 2^31) : outcome x = far x := by
  unfold outcome
  rw [BitVec.ult, mag_eq, decide_eq_false (by change ¬ _ < 0x25000000; omega), cond_f, Exp2m1.mag_ule,
    decide_eq_false (by change ¬ _ ≤ 0x3e000000; omega), cond_f]

/-! The ranges. -/

/-- The separation of the patches at scale `g`, in units of `2^(K-50)`. -/
def relOf (g : Nat) : Nat :=
  if g = 27 then 560 else if g = 28 then 76 else if g = 29 then 60 else if g = 30 then 52 else if g = 31 then 48
  else 46

/-- The separation of the spans at scale `g`: `r1 = 96 + 21*2^e` for `|x| < 2^(e-1)`, `e = 25 - g` or 0. -/
def r1Of (g : Nat) : Nat := 96 + 21*2^(25 - g)

/-- The parameters that the error bounds rely on. -/
def patchFits (r : Power.Patch) : Bool :=
  r.h == r.g + 60 && r.mul == 2654699869899991814 && r.rel == relOf r.g && decide (27 ≤ r.g) &&
    decide (0 < r.lo ∨ r.hi ≤ 0) && r.mix == Expm1.mixOf (decide (r.hi ≤ 0)) && r.sound &&
    Exp2m1.small r.lo r.hi r.g
def spanFits (r : Power.Span) : Bool :=
  r.r1 == r1Of r.g && r.r2 == 5 && decide (0 < r.lo ∨ r.hi ≤ 0) && r.mix == Expm1.mixOf (decide (r.hi ≤ 0)) &&
    r.sound && Exp2m1.small r.lo r.hi r.g && decide (18 ≤ r.g) && decide (r.g ≤ 26) &&
    decide (((r.step*2^(20+r.g) : Nat) - (rate : Int)).natAbs ≤ 2^(19+r.g))

theorem patches_fit : patches.all patchFits = true := by decide +kernel
theorem spans_fit : spans.all spanFits = true := by decide +kernel

/-- The ranges `[lo, hi)` for the scale `g`, in ascending order. -/
def patchEnds (g : Nat) (neg : Bool) : List Power.Patch :=
  let l := patches.filter fun r => r.g == g && decide (r.hi ≤ 0) == neg
  cond neg l.reverse l
def spanEnds (g : Nat) (neg : Bool) : List Power.Span :=
  let l := spans.filter fun r => r.g == g && decide (r.hi ≤ 0) == neg
  cond neg l.reverse l

/-- For `g = 27`, the point `|x| = 1/8` is `|s| = 2^24`. -/
theorem patches_cover : ((List.range 34).all fun i =>
    let e : Int := if i = 0 then 1 else 0
    covers ((patchEnds (27+i) false).map fun r => (r.lo, r.hi)) (2^23) (2^24+e) &&
    covers ((patchEnds (27+i) true).map fun r => (r.lo, r.hi)) (-2^24+1-e) (-2^23+1)) = true := by
  decide +kernel

/-- For `g = 26`, `|x| = 1/8` belongs to the patches; at or below `-8` the result is -1, from `0x421a209b`
on infinity. -/
theorem spans_cover : ((List.range 9).all fun i =>
    let e : Int := if i = 8 then 1 else 0
    covers ((spanEnds (18+i) false).map fun r => (r.lo, r.hi)) (2^23+e) (if i = 0 then 0x9a209b else 2^24) &&
    covers ((spanEnds (18+i) true).map fun r => (r.lo, r.hi))
      (if i < 3 then -2^23+1 else -2^24+1) (-2^23+1-e)) = true := by
  decide +kernel

theorem mem_patchEnds {g : Nat} {neg : Bool} {r : Power.Patch} (h : r ∈ patchEnds g neg) : r ∈ patches ∧ r.g = g := by
  unfold patchEnds at h
  dsimp only at h
  obtain ⟨m, p⟩ := Expm1.mem_ends h
  simp only [Bool.and_eq_true, beq_iff_eq] at p
  exact ⟨m, p.1⟩

theorem mem_spanEnds {g : Nat} {neg : Bool} {r : Power.Span} (h : r ∈ spanEnds g neg) : r ∈ spans ∧ r.g = g := by
  unfold spanEnds at h
  dsimp only at h
  obtain ⟨m, p⟩ := Expm1.mem_ends h
  simp only [Bool.and_eq_true, beq_iff_eq] at p
  exact ⟨m, p.1⟩

/-- The patch of an input with `2^-37 ≤ |x| ≤ 1/8`. -/
theorem find_patch {g : Nat} {s : Int} (g1 : 27 ≤ g) (g2 : g ≤ 60) (s1 : 2^23 ≤ s.natAbs)
    (s2 : s.natAbs < 2^24 ∨ (g = 27 ∧ s.natAbs ≤ 2^24)) :
    ∃ r ∈ patches, r.g = g ∧ r.lo ≤ s ∧ s < r.hi := by
  have c := List.all_eq_true.mp patches_cover (g-27) (List.mem_range.mpr (by omega))
  rw [Bool.and_eq_true, show 27 + (g-27) = g by omega] at c
  have e : (if g-27 = 0 then (1:Int) else 0) = if g = 27 then 1 else 0 := by split <;> split <;> omega
  rw [e] at c
  by_cases neg : s < 0
  · obtain ⟨r, mem, a, b⟩ := covers_sound (s := s) c.2 (by split <;> omega) (by omega)
    exact ⟨r, (mem_patchEnds mem).1, (mem_patchEnds mem).2, a, b⟩
  · obtain ⟨r, mem, a, b⟩ := covers_sound (s := s) c.1 (by omega) (by split <;> omega)
    exact ⟨r, (mem_patchEnds mem).1, (mem_patchEnds mem).2, a, b⟩

/-- The span of an input with `1/8 < |x|`, `-8 < x < 0x421a209b`. -/
theorem find_span {g : Nat} {s : Int} (g1 : 18 ≤ g) (g2 : g ≤ 26) (s1 : 2^23 ≤ s.natAbs)
    (s2 : s.natAbs < 2^24) (edge : g = 26 → s.natAbs ≠ 2^23) (high : 0 < s → g = 18 → s < 0x9a209b)
    (low : s < 0 → 21 ≤ g) :
    ∃ r ∈ spans, r.g = g ∧ r.lo ≤ s ∧ s < r.hi := by
  have c := List.all_eq_true.mp spans_cover (g-18) (List.mem_range.mpr (by omega))
  rw [Bool.and_eq_true, show 18 + (g-18) = g by omega] at c
  by_cases neg : s < 0
  · have l := low neg
    obtain ⟨r, mem, a, b⟩ := covers_sound (s := s) c.2 (by split <;> omega) (by split <;> omega)
    exact ⟨r, (mem_spanEnds mem).1, (mem_spanEnds mem).2, a, b⟩
  · obtain ⟨r, mem, a, b⟩ := covers_sound (s := s) c.1 (by split <;> omega) (by split <;> omega)
    exact ⟨r, (mem_spanEnds mem).1, (mem_spanEnds mem).2, a, b⟩

end AsIf.Exp10m1
