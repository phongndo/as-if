import AsIf.MathCore.SigmoidDerivRuns
import AsIf.MathCore.SigmoidDerivMain
import AsIf.MathCore.Expm1Branch

/-! The table of `as_if_sigmoid_derivf_cr`, and the ranges of its inputs. All inputs here are magnitudes. -/

namespace AsIf.SigmoidDeriv
open MathCore Real32 EFT EFT.Lane Grid Hyp AsIf.Quot
open AsIf.Exp (wordOf)

/-! The table. -/

/-- `y` is the rounded value at the positive word `x`. -/
noncomputable def hardOk (x y : W) : Bool :=
  let g := 150 - x.toNat / 2^23
  let s : Int := (2^23 + x.toNat % 2^23 : Nat)
  decide (val x = s*2^(149-g)) && decide (17 ≤ g ∧ g ≤ 60) && (slope 0).right g s y.toNat

theorem entries_ok : (hardMags.all fun x => hardOk x (as_if_sigmoid_derivf_cr x) &&
    (as_if_sigmoid_derivf_cr (x + 0x80000000#32) == as_if_sigmoid_derivf_cr x)) = true := by decide +kernel

/-! The ranges. -/

/-- The separations, from the error of the computation. -/
def rate (g : Nat) : Nat :=
  [2807, 1502, 849, 523, 343, 262, 221, 155, 133, 122, 116, 113, 112].getD (g-17) 111

/-- The parameters that the error bounds rely on. -/
def patchFits (r : Quot.Patch) : Bool := r.r1 == rate r.g && r.p == 52 && decide (0 < r.lo) && decide (r.hi ≤ 2^24)
def spanFits (r : Quot.Span) : Bool :=
  r.r1 == rate r.g && r.p == (if r.g ≤ 20 then 46 else 52) && decide (0 < r.lo) && decide (r.hi ≤ 2^24)

theorem patches_fit : patches.all patchFits = true := by decide +kernel
theorem spans_fit : spans.all spanFits = true := by decide +kernel

theorem patches_cover : ((List.range 11).all fun i =>
    covers ((patches.filter fun r => r.g == 26+i).map fun r => (r.lo, r.hi)) (2^23) (2^24)) = true := by
  decide +kernel

/-- The end of the inputs for the scale `g`. From `limit` on the result is 0. -/
def limit : Int := 13627829
def last (g : Nat) : Int := if g = 17 then limit else 2^24

theorem spans_cover : ((List.range 9).all fun i =>
    covers ((spans.filter fun r => r.g == 17+i).map fun r => (r.lo, r.hi)) (2^23) (last (17+i))) = true := by
  decide +kernel

/-- The patch of an input with `2^-13 ≤ x < 1/4`. -/
theorem find_patch {g : Nat} {s : Int} (g1 : 26 ≤ g) (g2 : g ≤ 36) (s1 : 2^23 ≤ s) (s2 : s < 2^24) :
    ∃ r ∈ patches, r.g = g ∧ r.lo ≤ s ∧ s < r.hi := by
  have c := List.all_eq_true.mp patches_cover (g-26) (List.mem_range.mpr (by omega))
  rw [show 26 + (g-26) = g by omega] at c
  obtain ⟨r, mem, a, b⟩ := covers_sound c s1 s2
  obtain ⟨mem, e⟩ := List.mem_filter.mp mem
  exact ⟨r, mem, by simpa using e, a, b⟩

/-- The span of an input from `1/4` on. -/
theorem find_span {g : Nat} {s : Int} (g1 : 17 ≤ g) (g2 : g ≤ 25) (s1 : 2^23 ≤ s) (s2 : s < last g) :
    ∃ r ∈ spans, r.g = g ∧ r.lo ≤ s ∧ s < r.hi := by
  have c := List.all_eq_true.mp spans_cover (g-17) (List.mem_range.mpr (by omega))
  rw [show 17 + (g-17) = g by omega] at c
  obtain ⟨r, mem, a, b⟩ := covers_sound c s1 s2
  obtain ⟨mem, e⟩ := List.mem_filter.mp mem
  exact ⟨r, mem, by simpa using e, a, b⟩

/-- The value at `limit` is below `2^-150`. -/
theorem limit_low : positive ⟨1, 0, 0⟩ (neg ((slope 0).mix 17 limit (2^20 - 1) 170)) 17 limit = true := by decide +kernel

end AsIf.SigmoidDeriv
