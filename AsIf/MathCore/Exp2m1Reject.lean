import AsIf.MathCore.Exp2m1Branch
import AsIf.MathCore.Exp2m1Ends
import AsIf.MathCore.Exp2m1Budget
import AsIf.MathCore.Exp2m1Lines
import AsIf.MathCore.Exp2m1Tail

/-!
The checks behind `exp2m1f` reject wrong facts. Each case is one of the real computations with
one thing changed, next to the unchanged one.
-/

namespace AsIf.Exp2m1
open Program MathCore Real32 EFT EFT.Lane Hyp Power

set_option maxRecDepth 100000
set_option Elab.async false

/-! The sweeps need each exception, and the right one. -/

/-- Five inputs of `patch0` around its exception 360747. -/
noncomputable def patchWith (skip : List Nat) : Bool :=
  Patch.swept { patch0 with lo := patch0.lo+360745, hi := patch0.lo+360750, skip := skip }

theorem patch_accepts : patchWith [2] = true := by decide +kernel
theorem patch_needs_exception : patchWith [] = false := by decide +kernel
theorem patch_needs_right_exception : patchWith [1] = false := by decide +kernel

/-- Five inputs of `span0` around its exception 1738, in its first cell. The sweep checks a whole block
of `2^15` inputs, which holds no other exception. -/
noncomputable def spanWith (skip : List Nat) : Bool :=
  Power.Span.part ({ span0 with lo := span0.lo+1736, hi := span0.lo+1741, count := 1, skip := skip } : Power.Span)
    0 1

theorem span_accepts : spanWith [2] = true := by decide +kernel
theorem span_needs_exception : spanWith [] = false := by decide +kernel
theorem span_needs_right_exception : spanWith [1] = false := by decide +kernel

/-- Inputs of `line0` from its exception 28081 on. The sweep checks a block of `2^15` inputs, which holds
five more exceptions. -/
def lineRest : List Nat := [8203, 10173, 18374, 26575, 28545]

noncomputable def lineWith (skip : List Nat) : Bool :=
  Line.swept { line0 with lo := line0.lo+28079, hi := line0.lo+28084, skip := skip ++ lineRest }

theorem line_accepts : lineWith [2] = true := by decide +kernel
theorem line_needs_exception : lineWith [] = false := by decide +kernel
theorem line_needs_right_exception : lineWith [1] = false := by decide +kernel

/-- The lines settle their exceptions only with the lists `left` and `lowLeft`. -/
theorem lines_need_left :
    (line0.settled 60 75 149 188894659314785808547840 51946031311566097350656 left 28081 &&
    !line0.settled 60 75 149 188894659314785808547840 51946031311566097350656 [] 28081 &&
    low.settled 149 149 150 188894659314785808547840 188894659314785808547840 lowLeft 1602303 &&
    !low.settled 149 149 150 188894659314785808547840 188894659314785808547840 [] 1602303) = true := by
  decide +kernel

/-! The facts about the ranges. -/

/-- The binade of the values must be the right one, at both ends. -/
theorem binade_is_checked : (patchEndsOk patch0 && !patchEndsOk { patch0 with K := patch0.K+1 } &&
    !patchEndsOk { patch0 with K := patch0.K-1 } && spanEndsOk span0 &&
    !spanEndsOk { span0 with K := span0.K+1 } && !spanEndsOk { span0 with K := span0.K-1 }) = true := by
  decide +kernel

/-- No range may be missing. -/
theorem every_range_is_needed :
    (covers ((patchEnds 59 false).map fun r => (r.lo, r.hi)) (2^23) (2^24) &&
    !covers (((patchEnds 59 false).eraseIdx 0).map fun r => (r.lo, r.hi)) (2^23) (2^24) &&
    covers ((spanEnds 25 false).map fun r => (r.lo, r.hi)) (2^23+1) (2^24) &&
    !covers (((spanEnds 25 false).eraseIdx 1).map fun r => (r.lo, r.hi)) (2^23+1) (2^24)) = true := by
  decide +kernel

/-- A smaller separation than the error bound needs does not fit, and neither does another step. -/
theorem separation_is_checked : (spanFits span0 && !spanFits { span0 with r1 := span0.r1-1 } &&
    !spanFits { span0 with step := span0.step+1 } &&
    patchFits patch0 && !patchFits { patch0 with rel := patch0.rel-1 }) = true := by decide +kernel

/-- The error of the near branch at the top of `patch0` is 35.2 units: 36 fits, 35 does not. -/
theorem budget_is_tight : (patchBudget { patch0 with rel := 36 } &&
    !patchBudget { patch0 with rel := 35 }) = true := by decide +kernel

/-! The point checks notice one unit in the last place. -/

/-- The exception 360747 of `patch0`. -/
noncomputable def nearPoint (f : W → W) : Bool :=
  pointOk checkNear hardWords (fun x ok => ok (f x)) 59 (8388608 + 360747)

theorem near_point_accepts : nearPoint (near ln2) = true := by decide +kernel
theorem near_point_rejects :
    (nearPoint (fun x => near ln2 x + 1#32) || nearPoint (fun x => near ln2 x - 1#32)) = false := by
  decide +kernel

/-- The exception 1738 of `span0`. -/
noncomputable def farPoint (f : W → W) : Bool :=
  pointOk checkFar skipWords (fun x ok => ok (f x)) 25 (8388609 + 1738)

theorem far_point_accepts : farPoint far = true := by decide +kernel
theorem far_point_rejects : (farPoint (fun x => far x + 1#32) || farPoint (fun x => far x - 1#32)) = false := by
  decide +kernel

/-- `x = 25` is a tie: `2^25 - 1` is a midpoint, and the point check cannot settle it. -/
theorem tie_is_not_a_point : pointOk checkFar hardWords fast 19 (25*2^19) = false := by decide +kernel

/-! The table of hard cases. -/

/-- An entry may not be one unit off, or have the other sign. -/
theorem hard_rejects : (ASIF_HARD_EXP2M1.all fun l => hardOk (at1 l 0#32) (at1 l 1#32) &&
    !hardOk (at1 l 0#32) (at1 l 1#32 + 1#32) && !hardOk (at1 l 0#32) (at1 l 1#32 - 1#32) &&
    !hardOk (at1 l 0#32) (at1 l 1#32 ^^^ 0x80000000#32)) = true := by decide +kernel

/-! The error analysis of the series needs every low word. -/

/-- Drop the low part of `1/6`. -/
def lostLow : Op → Op
  | .const 0xb1aaaaab#32 => .const 0#32
  | op => op

theorem error_needs_low_part : check (2^90) (program.map lostLow) (begin (711*2^148) 134)
    (close (2^90) (100*2^108) (2^160*55/100) 99 102 103 Expm1.coeffs) = false := by decide +kernel

/-! The ends of the branches are sharp. -/

theorem ends_are_sharp : as_if_exp2m1f_cr 0x42ffffff#32 = 0x7f7fffa7#32 ∧
    as_if_exp2m1f_cr 0xc1c7ffff#32 = 0xbf7fffff#32 ∧ as_if_exp2m1f_cr 0xc1c80000#32 = 0xbf800000#32 ∧
    as_if_exp2m1f_cr 0x41c80000#32 = 0x4c000000#32 ∧ as_if_exp2m1f_cr 0x25ffffff#32 = 0x25b17217#32 ∧
    as_if_exp2m1f_cr 0x26000000#32 = 0x25b17218#32 ∧ as_if_exp2m1f_cr 0x3e800000#32 = 0x3e41bf83#32 ∧
    as_if_exp2m1f_cr 0x3e800001#32 = 0x3e41bf84#32 := by decide +kernel

end AsIf.Exp2m1
