import AsIf.MathCore.SechRuns
import AsIf.MathCore.SechMain
import AsIf.MathCore.Expm1Branch

/-! The table of `as_if_sechf_cr`, and the ranges of its inputs. All inputs here are magnitudes. -/

namespace AsIf.Sech
open MathCore Real32 EFT EFT.Lane Grid Hyp
open AsIf.Exp (wordOf)
open AsIf.Expm1 (small)

/-! The table. -/

/-- `y` is the rounded value at the magnitude `x`. -/
def hardOk (x y : W) : Bool :=
  let g := 150 - x.toNat / 2^23
  let s : Int := (2^23 + x.toNat % 2^23 : Nat)
  decide (val x = s*2^(149-g)) && decide (17 ≤ g ∧ g ≤ 60) && over g s y.toNat

/-- The table holds the right value for both signs. -/
theorem entries_ok : (hardWords.all fun x => hardOk (x &&& 0x7fffffff#32) (as_if_sechf_cr x)) = true := by
  decide +kernel

/-- **What a point check proves.** -/
theorem point_sound {g : Nat} {s : Int} {x : W} (hx : wordOf g s = x) (soft : x ∉ hardWords)
    (h : pointOk hardWords outcomeF g s = true) : over g s (outcome x).toNat = true := by
  unfold pointOk at h
  rw [forceWord_eq, hx, Bool.or_eq_true] at h
  have h := h.resolve_left fun m => soft (List.contains_iff_mem.mp m)
  exact outcomeF_sound h

/-! The ranges. -/

/-- The separation of the spans for the scale `g`, in units of `2^-48` of the value. -/
def rate (g : Nat) : Nat := [670, 346, 201, 120, 78, 58, 49, 41, 36].getD (g-17) 33

theorem rate_top {g : Nat} (h : 26 ≤ g) : rate g = 33 := by
  unfold rate
  rw [List.getD, List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)]; rfl

theorem rate_pos (g : Nat) : 1 ≤ rate g := by
  by_cases h : 26 ≤ g
  · rw [rate_top h]; decide
  · have all : ((List.range 26).all fun g => decide (1 ≤ rate g)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all g (List.mem_range.mpr (by omega)))

/-- The parameters that the error bounds rely on. -/
def spanFits (r : Span) : Bool :=
  r.r1 == 4*rate r.g && r.n == (if r.g ≤ 20 then 6 else 8) && r.free == decide (r.g ≤ 19) &&
    decide (2^23 ≤ r.lo) && r.ok && small r.lo r.hi (r.g+1)

theorem spans_fit : spans.all spanFits = true := by decide +kernel

/-- The end of the inputs for the scale `g`: 106 is the last one. -/
def last (g : Nat) : Int := if g = 17 then 106*2^17 else 2^24

theorem spans_cover : ((List.range 20).all fun i =>
    covers ((spans.filter fun r => r.g == 17+i).map fun r => (r.lo, r.hi)) (2^23) (last (17+i))) = true := by
  decide +kernel

/-- The span of an input with `2^-13 ≤ x < 106`. -/
theorem find_span {g : Nat} {s : Int} (g1 : 17 ≤ g) (g2 : g ≤ 36) (s1 : 2^23 ≤ s) (s2 : s < last g) :
    ∃ r ∈ spans, r.g = g ∧ r.lo ≤ s ∧ s < r.hi := by
  have c := List.all_eq_true.mp spans_cover (g-17) (List.mem_range.mpr (by omega))
  rw [show 17 + (g-17) = g by omega] at c
  obtain ⟨r, mem, a, b⟩ := covers_sound c s1 s2
  obtain ⟨mem, e⟩ := List.mem_filter.mp mem
  exact ⟨r, mem, by simpa using e, a, b⟩

end AsIf.Sech
