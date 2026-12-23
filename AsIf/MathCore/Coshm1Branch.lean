import AsIf.MathCore.Coshm1Runs
import AsIf.MathCore.Coshm1Main
import AsIf.MathCore.Expm1Branch

/-! The table of `as_if_coshm1f_cr`, and the ranges of its inputs. All inputs here are magnitudes. -/

namespace AsIf.Coshm1
open MathCore Real32 EFT EFT.Lane Grid Hyp
open AsIf.Exp (wordOf)
open AsIf.Expm1 (small)

/-! The table. -/

/-- `y` is the rounded value at the positive word `x`. -/
def hardOk (x y : W) : Bool :=
  let g := 150 - x.toNat / 2^23
  let s : Int := (2^23 + x.toNat % 2^23 : Nat)
  decide (val x = s*2^(149-g)) && decide (17 ≤ g ∧ g ≤ 60) && between ⟨1, 1, -2⟩ 2 g s y.toNat

theorem entries_ok : (hardMags.all fun x => hardOk x (as_if_coshm1f_cr x) &&
    (as_if_coshm1f_cr (x + 0x80000000#32) == as_if_coshm1f_cr x)) = true := by decide +kernel

/-- **What a point check proves.** -/
theorem point_sound {m : Mix} {g : Nat} {s : Int} {x : W} (hx : wordOf g s = x) (soft : x ∉ hardWords)
    (h : pointOk m 2 hardWords fast g s = true) : between m 2 g s ((outcome x).toNat % 2^31) = true := by
  unfold pointOk at h
  rw [forceWord_eq, hx, Bool.or_eq_true] at h
  have h := h.resolve_left fun m => soft (List.contains_iff_mem.mp m)
  exact fast_sound h

/-! The ranges. -/

/-- The separation of the spans: for `1/2 ≤ x < 1` it depends on the binade `K` of the value. -/
def rate (g : Nat) (K : Int) : Nat :=
  if g = 25 then 53 else if g = 24 then (if K = -2 then 175 else if K = -1 then 206 else 263) else 223 + 40*2^(23-g)

/-- The parameters that the error bounds rely on. -/
def patchFits (r : Patch) : Bool :=
  (if r.g ≤ 36 then r.d == 2 && r.rel == 84 else r.d == 4 && r.rel == 2^25) &&
    decide (0 < r.lo) && r.mix == ⟨1, 1, -2⟩ && r.ok && small r.lo r.hi r.g
def spanFits (r : Span) : Bool :=
  r.r1 == rate r.g r.K && r.r2 == 0 && decide (0 < r.lo) && r.mix == ⟨1, 1, -2⟩ && r.ok && small r.lo r.hi r.g

theorem patches_fit : patches.all patchFits = true := by decide +kernel
theorem spans_fit : spans.all spanFits = true := by decide +kernel

theorem patches_cover : ((List.range 21).all fun i =>
    covers ((patches.filter fun r => r.g == 26+i).map fun r => (r.lo, r.hi)) (2^23) (2^24)) = true := by
  decide +kernel

/-- The first input for the scale `g`: `1/2` belongs to the polynomial, as `2^24/2^25`. -/
def first (g : Nat) : Int := if g = 24 then 2^23+1 else 2^23
def last (g : Nat) : Int := if g = 25 then 2^24+1 else if g = 18 then 36*2^18 else 2^24

theorem spans_cover : ((List.range 8).all fun i =>
    covers ((spans.filter fun r => r.g == 18+i).map fun r => (r.lo, r.hi)) (first (18+i)) (last (18+i))) = true := by
  decide +kernel

/-- The patch of an input with `2^-23 ≤ x < 1/4`. -/
theorem find_patch {g : Nat} {s : Int} (g1 : 26 ≤ g) (g2 : g ≤ 46) (s1 : 2^23 ≤ s) (s2 : s < 2^24) :
    ∃ r ∈ patches, r.g = g ∧ r.lo ≤ s ∧ s < r.hi := by
  have c := List.all_eq_true.mp patches_cover (g-26) (List.mem_range.mpr (by omega))
  rw [show 26 + (g-26) = g by omega] at c
  obtain ⟨r, mem, a, b⟩ := covers_sound c s1 s2
  obtain ⟨mem, e⟩ := List.mem_filter.mp mem
  exact ⟨r, mem, by simpa using e, a, b⟩

/-- The span of an input with `1/4 ≤ x < 36`. -/
theorem find_span {g : Nat} {s : Int} (g1 : 18 ≤ g) (g2 : g ≤ 25) (s1 : first g ≤ s) (s2 : s < last g) :
    ∃ r ∈ spans, r.g = g ∧ r.lo ≤ s ∧ s < r.hi := by
  have c := List.all_eq_true.mp spans_cover (g-18) (List.mem_range.mpr (by omega))
  rw [show 18 + (g-18) = g by omega] at c
  obtain ⟨r, mem, a, b⟩ := covers_sound c s1 s2
  obtain ⟨mem, e⟩ := List.mem_filter.mp mem
  exact ⟨r, mem, by simpa using e, a, b⟩

end AsIf.Coshm1
