import AsIf.MathCore.Expm1Runs
import AsIf.MathCore.Expm1Main
import AsIf.MathCore.Compare

/-! The branches of `as_if_expm1f_cr`, its table, and the ranges of its inputs. -/

namespace AsIf.Expm1
open MathCore Real32 EFT EFT.Lane Grid Hyp
open AsIf.Exp (wordOf word_at)

/-- The function with `o` for the result of an ordinary input. -/
def body (x o : W) : W :=
  cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x) <|
  cond (x &&& 0x7fffffff#32 == 0#32) x <|
  cond (BitVec.ule 0xc18aa123#32 x && BitVec.ule x 0xff800000#32) (fneg 0x3f800000#32) <|
  cond (BitVec.ule 0x42b17218#32 x && BitVec.ule x 0x7f800000#32) 0x7f800000#32 <|
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x33000000#32) x <|
  cond ((((ASIF_BLOOM1_EXPM1 >>> ((x * 0x9e3779b1#32) >>> 26).toNat) &&&
      (ASIF_BLOOM2_EXPM1 >>> ((x * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
    (match search (fun k => cond (x == at1 (at2 ASIF_HARD_EXPM1 (BitVec.ofNat 32 k)) 0#32)
        (some (at1 (at2 ASIF_HARD_EXPM1 (BitVec.ofNat 32 k)) 1#32)) none) 9 with
      | some r => r
      | none => o) o

theorem unfolded (x : W) : as_if_expm1f_cr x = body x (outcome x) := rfl

theorem tests (x : W) :
    BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = decide (0x7f800000 < x.toNat % 2^31) ∧
    (x &&& 0x7fffffff#32 == 0#32) = decide (x.toNat % 2^31 = 0) ∧
    (BitVec.ule 0xc18aa123#32 x && BitVec.ule x 0xff800000#32) =
      decide (0xc18aa123 ≤ x.toNat ∧ x.toNat ≤ 0xff800000) ∧
    (BitVec.ule 0x42b17218#32 x && BitVec.ule x 0x7f800000#32) =
      decide (0x42b17218 ≤ x.toNat ∧ x.toNat ≤ 0x7f800000) ∧
    BitVec.ult (x &&& 0x7fffffff#32) 0x33000000#32 = decide (x.toNat % 2^31 < 0x33000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [BitVec.ult, mag_eq]; rfl
  · rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← mag_eq]
    exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  · rw [Bool.decide_and]; rfl
  · rw [Bool.decide_and]; rfl
  · rw [BitVec.ult, mag_eq]; rfl

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) : as_if_expm1f_cr x = fadd x x := by
  rw [unfolded, body, (tests x).1, decide_eq_true h, cond_t]

theorem of_zero {x : W} (h : x.toNat % 2^31 = 0) : as_if_expm1f_cr x = x := by
  obtain ⟨c1, c2, -⟩ := tests x
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_true h, cond_t]

theorem of_low {x : W} (h1 : 0xc18aa123 ≤ x.toNat) (h2 : x.toNat ≤ 0xff800000) :
    as_if_expm1f_cr x = 0xbf800000#32 := by
  obtain ⟨c1, c2, c3, -⟩ := tests x
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_false (by omega), cond_f, c3,
    decide_eq_true ⟨h1, h2⟩, cond_t]
  decide +kernel

theorem of_high {x : W} (h1 : 0x42b17218 ≤ x.toNat) (h2 : x.toNat ≤ 0x7f800000) :
    as_if_expm1f_cr x = 0x7f800000#32 := by
  obtain ⟨c1, c2, c3, c4, -⟩ := tests x
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_false (by omega), cond_f, c3,
    decide_eq_false (by omega), cond_f, c4, decide_eq_true ⟨h1, h2⟩, cond_t]

theorem of_tiny {x : W} (h1 : x.toNat % 2^31 ≠ 0) (h2 : x.toNat % 2^31 < 0x33000000) :
    as_if_expm1f_cr x = x := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := tests x
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_false h1, cond_f, c3,
    decide_eq_false (by omega), cond_f, c4, decide_eq_false (by omega), cond_f, c5, decide_eq_true h2, cond_t]

/-- The branch for ordinary inputs, table included. -/
theorem ordinary {x : W} (h1 : 0x33000000 ≤ x.toNat % 2^31)
    (h2 : x.toNat < 0x42b17218 ∨ (2^31 ≤ x.toNat ∧ x.toNat < 0xc18aa123)) (soft : x ∉ hardWords) :
    as_if_expm1f_cr x = outcome x := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := tests x
  have none : search (fun k => cond (x == at1 (at2 ASIF_HARD_EXPM1 (BitVec.ofNat 32 k)) 0#32)
      (some (at1 (at2 ASIF_HARD_EXPM1 (BitVec.ofNat 32 k)) 1#32)) none) 9 = none := by
    apply search_none
    intro i hi
    have ne : x ≠ at1 (at2 ASIF_HARD_EXPM1 (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      apply soft
      rw [h]
      have all : ((List.range 9).all fun i =>
          hardWords.contains (at1 (at2 ASIF_HARD_EXPM1 (BitVec.ofNat 32 i)) 0#32)) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_false (by omega), cond_f, c3,
    decide_eq_false (by omega), cond_f, c4, decide_eq_false (by omega), cond_f, c5,
    decide_eq_false (by omega), cond_f, none]
  exact Bool.cond_self _ (outcome x)

/-! The table. -/

/-- `y` is the rounded value at the word `x`. -/
def hardOk (x y : W) : Bool :=
  let g := 150 - x.toNat % 2^31 / 2^23
  let m : Nat := 2^23 + x.toNat % 2^23
  let neg := decide (2^31 ≤ x.toNat)
  let s : Int := cond neg (-m) m
  decide (val x = s*2^(149-g)) && decide (g ≤ 60) && (decide (2^31 ≤ y.toNat) == neg) &&
    between (mixOf neg) 1 g s (y.toNat % 2^31)

theorem entries_ok : (hardWords.all fun x => hardOk x (as_if_expm1f_cr x)) = true := by decide +kernel

/-- **What a point check proves.** -/
theorem point_sound {m : Mix} {g : Nat} {s : Int} {x : W} (hx : wordOf g s = x) (soft : x ∉ hardWords)
    (h : pointOk m 1 hardWords fast g s = true) : between m 1 g s ((outcome x).toNat % 2^31) = true := by
  unfold pointOk at h
  rw [forceWord_eq, hx, Bool.or_eq_true] at h
  have h := h.resolve_left fun m => soft (List.contains_iff_mem.mp m)
  exact fast_sound h

/-! The distance of neighboring words. -/

theorem value_bound (i : Nat) : value F.n i ≤ (2^24-1)*spacing F.n i := by
  have := Division.mant_lt (n := 2^23) (by decide) i
  change Dyadic.mant (2^23) i*spacing (2^23) i ≤ (2^24-1)*spacing (2^23) i
  exact Nat.mul_le_mul_right _ (by omega)

theorem value_steps_low {n : Nat} (h : 0 < n) : value F.n n + 2^24*value F.n (n-1) ≤ 2^24*value F.n n := by
  have s := Grid.step (n := F.n) (by decide) (n-1)
  rw [show n-1+1 = n by omega] at s
  have b := value_bound (n-1)
  omega

theorem value_steps_high (n : Nat) : value F.n n + 2^24*value F.n n ≤ 2^24*value F.n (n+1) := by
  have s := Grid.step (n := F.n) (by decide) n
  have b := value_bound n
  omega

/-! The ranges. -/

/-- The ends of a range are at most 128. -/
def small (lo hi : Int) (g : Nat) : Bool := decide (lo.natAbs ≤ 2^25 ∧ (hi-1).natAbs ≤ 2^25 ∧ 18 ≤ g)

/-- The parameters that the error bounds rely on. -/
def patchFits (r : Patch) : Bool :=
  r.d == 2 && r.rel == (if r.g = 26 then 164 else 43) && decide (0 < r.lo ∨ r.hi ≤ 0) &&
    r.mix == mixOf (decide (r.hi ≤ 0)) && r.ok && small r.lo r.hi r.g
def spanFits (r : Span) : Bool :=
  r.r1 == 84 + 21*2^(24-r.g) && r.r2 == 5 && decide (0 < r.lo ∨ r.hi ≤ 0) &&
    r.mix == mixOf (decide (r.hi ≤ 0)) && r.ok && small r.lo r.hi r.g

theorem patches_fit : patches.all patchFits = true := by decide +kernel
theorem spans_fit : spans.all spanFits = true := by decide +kernel

/-- The ranges `[lo, hi)` for the scale `g`, in ascending order. -/
def patchEnds (g : Nat) (neg : Bool) : List Patch :=
  let l := patches.filter fun r => r.g == g && decide (r.hi ≤ 0) == neg
  cond neg l.reverse l
def spanEnds (g : Nat) (neg : Bool) : List Span :=
  let l := spans.filter fun r => r.g == g && decide (r.hi ≤ 0) == neg
  cond neg l.reverse l

/-- For `g = 26`, the point `|x| = 1/4` is `|s| = 2^24`. -/
theorem patches_cover : ((List.range 23).all fun i =>
    let e : Int := if i = 0 then 1 else 0
    covers ((patchEnds (26+i) false).map fun r => (r.lo, r.hi)) (2^23) (2^24+e) &&
    covers ((patchEnds (26+i) true).map fun r => (r.lo, r.hi)) (-2^24+1-e) (-2^23+1)) = true := by
  decide +kernel

theorem spans_cover : ((List.range 7).all fun i =>
    let e : Int := if i = 6 then 1 else 0
    covers ((spanEnds (19+i) false).map fun r => (r.lo, r.hi)) (2^23+e) (2^24) &&
    covers ((spanEnds (19+i) true).map fun r => (r.lo, r.hi)) (if i = 0 then -0x8aa122 else -2^24+1)
      (-2^23+1-e)) = true := by
  decide +kernel

theorem mem_ends {α : Type} {p : α → Bool} {l : List α} {neg : Bool} {r : α}
    (h : r ∈ cond neg (l.filter p).reverse (l.filter p)) : r ∈ l ∧ p r = true := by
  cases neg
  · rw [cond_f] at h; exact List.mem_filter.mp h
  · rw [cond_t, List.mem_reverse] at h; exact List.mem_filter.mp h

theorem mem_patchEnds {g : Nat} {neg : Bool} {r : Patch} (h : r ∈ patchEnds g neg) : r ∈ patches ∧ r.g = g := by
  unfold patchEnds at h
  dsimp only at h
  obtain ⟨m, p⟩ := mem_ends h
  simp only [Bool.and_eq_true, beq_iff_eq] at p
  exact ⟨m, p.1⟩

theorem mem_spanEnds {g : Nat} {neg : Bool} {r : Span} (h : r ∈ spanEnds g neg) : r ∈ spans ∧ r.g = g := by
  unfold spanEnds at h
  dsimp only at h
  obtain ⟨m, p⟩ := mem_ends h
  simp only [Bool.and_eq_true, beq_iff_eq] at p
  exact ⟨m, p.1⟩

/-- The patch of an input with `2^-25 ≤ |x| ≤ 1/4`. -/
theorem find_patch {g : Nat} {s : Int} (g1 : 26 ≤ g) (g2 : g ≤ 48) (s1 : 2^23 ≤ s.natAbs)
    (s2 : s.natAbs < 2^24 ∨ (g = 26 ∧ s.natAbs ≤ 2^24)) :
    ∃ r ∈ patches, r.g = g ∧ r.lo ≤ s ∧ s < r.hi := by
  have c := List.all_eq_true.mp patches_cover (g-26) (List.mem_range.mpr (by omega))
  rw [Bool.and_eq_true, show 26 + (g-26) = g by omega] at c
  have e : (if g-26 = 0 then (1:Int) else 0) = if g = 26 then 1 else 0 := by split <;> split <;> omega
  rw [e] at c
  by_cases neg : s < 0
  · obtain ⟨r, mem, a, b⟩ := covers_sound (s := s) c.2 (by split <;> omega) (by omega)
    exact ⟨r, (mem_patchEnds mem).1, (mem_patchEnds mem).2, a, b⟩
  · obtain ⟨r, mem, a, b⟩ := covers_sound (s := s) c.1 (by omega) (by split <;> omega)
    exact ⟨r, (mem_patchEnds mem).1, (mem_patchEnds mem).2, a, b⟩

/-- The span of an input with `1/4 < |x| < 32`. -/
theorem find_span {g : Nat} {s : Int} (g1 : 19 ≤ g) (g2 : g ≤ 25) (s1 : 2^23 ≤ s.natAbs)
    (s2 : s.natAbs < 2^24) (edge : g = 25 → s.natAbs ≠ 2^23) (low : g = 19 → -0x8aa122 ≤ s) :
    ∃ r ∈ spans, r.g = g ∧ r.lo ≤ s ∧ s < r.hi := by
  have c := List.all_eq_true.mp spans_cover (g-19) (List.mem_range.mpr (by omega))
  rw [Bool.and_eq_true, show 19 + (g-19) = g by omega] at c
  by_cases neg : s < 0
  · obtain ⟨r, mem, a, b⟩ := covers_sound (s := s) c.2 (by split <;> omega) (by split <;> omega)
    exact ⟨r, (mem_spanEnds mem).1, (mem_spanEnds mem).2, a, b⟩
  · obtain ⟨r, mem, a, b⟩ := covers_sound (s := s) c.1 (by split <;> omega) (by omega)
    exact ⟨r, (mem_spanEnds mem).1, (mem_spanEnds mem).2, a, b⟩

end AsIf.Expm1
