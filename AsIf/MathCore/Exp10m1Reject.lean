import AsIf.MathCore.Exp10m1Branch
import AsIf.MathCore.Exp10m1Ends
import AsIf.MathCore.Exp10m1Budget
import AsIf.MathCore.Exp10m1Lines
import AsIf.MathCore.Exp10m1Tail

/-!
The checks behind `exp10m1f` reject wrong facts. Each case is one of the real computations with
one thing changed, next to the unchanged one.
-/

namespace AsIf.Exp10m1
open Program MathCore Real32 EFT EFT.Lane Hyp Power
open AsIf.Exp2m1 (program begin)

set_option maxRecDepth 100000
set_option Elab.async false

/-! The sweeps need each exception, and the right one. -/

/-- Five inputs of `patch0` around its exception 627702, which is 0.1 separations from a midpoint. -/
noncomputable def patchWith (skip : List Nat) : Bool :=
  Patch.swept { patch0 with lo := patch0.lo+627700, hi := patch0.lo+627705, skip := skip }

theorem patch_accepts : patchWith [2] = true := by decide +kernel
theorem patch_needs_exception : patchWith [] = false := by decide +kernel
theorem patch_needs_right_exception : patchWith [1] = false := by decide +kernel

/-- Five inputs of `span0` around its exception 15699 (0.42 separations), in its first cell. The sweep
checks a whole block of `2^15` inputs, which holds no other exception. -/
noncomputable def spanWith (skip : List Nat) : Bool :=
  Power.Span.part ({ span0 with lo := span0.lo+15697, hi := span0.lo+15702, count := 1, skip := skip } : Power.Span)
    0 1

theorem span_accepts : spanWith [2] = true := by decide +kernel
theorem span_needs_exception : spanWith [] = false := by decide +kernel
theorem span_needs_right_exception : spanWith [1] = false := by decide +kernel

/-- Inputs of `line0` from its exception 3005 (0.1 of `D`) on. The sweep checks a block of `2^15` inputs,
which holds seven more exceptions. -/
def lineRest : List Nat := [3677, 7081, 10756, 17835, 21510, 24914, 28589]

noncomputable def lineWith (skip : List Nat) : Bool :=
  Line.swept { line0 with lo := line0.lo+3003, hi := line0.lo+3008, skip := skip ++ lineRest }

theorem line_accepts : lineWith [2] = true := by decide +kernel
theorem line_needs_exception : lineWith [] = false := by decide +kernel
theorem line_needs_right_exception : lineWith [1] = false := by decide +kernel

/-- The lines settle their exceptions only with the lists `left` and `lowLeft`. -/
theorem lines_need_left :
    (line0.settled 61 77 149 755578637259143234191360 245563057109221551112192 left 60179 &&
    !line0.settled 61 77 149 755578637259143234191360 245563057109221551112192 [] 60179 &&
    low.settled 149 149 150 755578637259143234191360 755578637259143234191360 lowLeft 477506 &&
    !low.settled 149 149 150 755578637259143234191360 755578637259143234191360 [] 477506) = true := by
  decide +kernel

/-! The facts about the ranges. -/

/-- The binade of the values must be the right one, at both ends. -/
theorem binade_is_checked : (patchEndsOk patch0 && !patchEndsOk { patch0 with K := patch0.K+1 } &&
    !patchEndsOk { patch0 with K := patch0.K-1 } && spanEndsOk span0 &&
    !spanEndsOk { span0 with K := span0.K+1 } && !spanEndsOk { span0 with K := span0.K-1 }) = true := by
  decide +kernel

/-- No range may be missing. -/
theorem every_range_is_needed :
    (covers ((patchEnds 60 false).map fun r => (r.lo, r.hi)) (2^23) (2^24) &&
    !covers (((patchEnds 60 false).eraseIdx 0).map fun r => (r.lo, r.hi)) (2^23) (2^24) &&
    covers ((spanEnds 26 false).map fun r => (r.lo, r.hi)) (2^23+1) (2^24) &&
    !covers (((spanEnds 26 false).eraseIdx 1).map fun r => (r.lo, r.hi)) (2^23+1) (2^24)) = true := by
  decide +kernel

/-- A smaller separation than the error bound needs does not fit, and neither does another step. -/
theorem separation_is_checked : (spanFits span0 && !spanFits { span0 with r1 := span0.r1-1 } &&
    !spanFits { span0 with step := span0.step+1 } &&
    patchFits patch0 && !patchFits { patch0 with rel := patch0.rel-1 }) = true := by decide +kernel

/-- The error of the near branch at the top of `patch0` is 39.6 units: 40 fits, 39 does not. -/
theorem budget_is_tight : (patchBudget { patch0 with rel := 40 } &&
    !patchBudget { patch0 with rel := 39 }) = true := by decide +kernel

/-! The point checks notice one unit in the last place. -/

/-- The exception 627702 of `patch0`. -/
noncomputable def nearPoint (f : W → W) : Bool :=
  pointOk checkNear hardWords (fun x ok => ok (f x)) 60 (8388608 + 627702)

theorem near_point_accepts : nearPoint (Power.near ln10) = true := by decide +kernel
theorem near_point_rejects :
    (nearPoint (fun x => Power.near ln10 x + 1#32) || nearPoint (fun x => Power.near ln10 x - 1#32)) = false := by
  decide +kernel

/-- The exception 15699 of `span0`. -/
noncomputable def farPoint (f : W → W) : Bool :=
  pointOk checkFar hardWords (fun x ok => ok (f x)) 26 (8388609 + 15699)

theorem far_point_accepts : farPoint far = true := by decide +kernel
theorem far_point_rejects : (farPoint (fun x => far x + 1#32) || farPoint (fun x => far x - 1#32)) = false := by
  decide +kernel

/-! The table of hard cases. -/

/-- An entry may not be one unit off, or have the other sign. -/
theorem hard_rejects : (ASIF_HARD_EXP10M1.all fun l => hardOk (at1 l 0#32) (at1 l 1#32) &&
    !hardOk (at1 l 0#32) (at1 l 1#32 + 1#32) && !hardOk (at1 l 0#32) (at1 l 1#32 - 1#32) &&
    !hardOk (at1 l 0#32) (at1 l 1#32 ^^^ 0x80000000#32)) = true := by decide +kernel

/-! The error analysis of the series needs every low word. -/

/-- Drop the low part of `1/6`. -/
def dropLow : Op → Op
  | .const 0xb1aaaaab#32 => .const 0#32
  | op => op

theorem error_needs_low_part : check (2^90) (program.map dropLow) (begin (1179*2^148) 135)
    (close (2^90) (600*2^108) (2^160*56/100) 99 102 103 Expm1.coeffs) = false := by decide +kernel

/-! The ends of the branches are sharp. -/

theorem ends_are_sharp : as_if_exp10m1f_cr 0x421a209a#32 = 0x7f7fffb3#32 ∧
    as_if_exp10m1f_cr 0x421a209b#32 = 0x7f800000#32 ∧ as_if_exp10m1f_cr 0xc0ffffff#32 = 0xbf800000#32 ∧
    as_if_exp10m1f_cr 0x24ffffff#32 = 0x25935d8d#32 ∧ as_if_exp10m1f_cr 0x25000000#32 = 0x25935d8e#32 ∧
    as_if_exp10m1f_cr 0x3e000000#32 = 0x3eaac352#32 ∧ as_if_exp10m1f_cr 0x3e000001#32 = 0x3eaac354#32 ∧
    as_if_exp10m1f_cr 0xbe000000#32 = 0xbe800dde#32 ∧ as_if_exp10m1f_cr 0xbe000001#32 = 0xbe800ddf#32 := by
  decide +kernel

end AsIf.Exp10m1
