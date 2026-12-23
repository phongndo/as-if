import AsIf.MathCore.Coshm1Branch
import AsIf.MathCore.Coshm1Near

/-!
The checks behind `coshm1f` reject wrong facts. Each case is one of the real computations with
one thing changed, next to the unchanged one.
-/

namespace AsIf.Coshm1
open Program MathCore Real32 EFT EFT.Lane Hyp Model
open AsIf.Exp (wordOf)

set_option maxRecDepth 100000
set_option Elab.async false

/-! Every sweep engine needs each exception, and the right one. -/

noncomputable def cellWith (r : Span) (i : Nat) (skip : List Nat) : Bool :=
  Span.part { r with skip := skip } i 1

theorem step_accepts : cellWith span10 1 [104736] = true := by decide +kernel
theorem step_needs_exception : cellWith span10 1 [] = false := by decide +kernel
theorem step_needs_right_exception : cellWith span10 1 [104737] = false := by decide +kernel

/-- Five inputs around an exception of a patch. -/
noncomputable def pointWith (skip : List Nat) : Bool :=
  Patch.swept { patch20 with lo := patch20.lo+141695, hi := patch20.lo+141700, skip := skip }

theorem patch_accepts : pointWith [2] = true := by decide +kernel
theorem patch_needs_exception : pointWith [] = false := by decide +kernel
theorem patch_needs_right_exception : pointWith [1] = false := by decide +kernel

/-- The cell of the first run that holds its first exception. -/
noncomputable def topWith (skip : List Nat) : Bool := Exp.Run.part { run0 with skip := skip } 8 1

theorem top_accepts : topWith [40053] = true := by decide +kernel
theorem top_needs_exception : topWith [] = false := by decide +kernel

/-! The facts about the ranges. -/

/-- A span must cover its inputs: neither the first nor the last cell may be missing. -/
theorem span_needs_every_cell : (span10.sound &&
    !Span.sound { span10 with c0 := span10.c0+1, count := span10.count-1 } &&
    !Span.sound { span10 with count := span10.count-1 }) = true := by decide +kernel

/-- The binade of the values must be the right one, at both ends. -/
theorem binade_is_checked : (span10.ok && !Span.ok { span10 with K := span10.K+1 } &&
    !Span.ok { span10 with K := span10.K-1 } && !Span.ok { span10 with hi := span10.hi+1000 } &&
    patch20.ok && !Patch.ok { patch20 with K := patch20.K+1 } &&
    !Patch.ok { patch20 with K := patch20.K-1 }) = true := by decide +kernel

/-- No range may be missing. -/
theorem every_range_is_needed :
    (covers ((spans.filter fun r => r.g == 19).map fun r => (r.lo, r.hi)) (first 19) (last 19) &&
    !covers (((spans.filter fun r => r.g == 19).eraseIdx 1).map fun r => (r.lo, r.hi)) (first 19) (last 19)) = true := by
  decide +kernel

/-- A smaller separation than the error bound needs does not fit. -/
theorem separation_is_checked : (spanFits span10 && !spanFits { span10 with r1 := span10.r1-1 } &&
    patchFits patch20 && !patchFits { patch20 with rel := patch20.rel-1 } &&
    patchFits patch0 && !patchFits { patch0 with rel := patch0.rel-1 }) = true := by decide +kernel

/-! The point checks notice one unit in the last place and every lost low word. -/

noncomputable def point (g : Nat) (s : Int) (f : W → W) : Bool :=
  pointOk ⟨1, 1, -2⟩ 2 hardWords (fun x ok => ok (f x)) g s

/-- The result from `2^-13` to `1/2` without the low word of `a^2`. -/
def plain (a : W) : W :=
  let d := asif_df_mul ⟨(asif_df_2prod a a).hi, 0#32⟩ (tail (asif_df_2prod a a))
  fadd d.hi d.lo

/-- The result elsewhere without the low word of `e^(-a/2)`. -/
def lossy (a : W) : W := squared (minus (up a).1 ⟨(down a).1.hi, 0#32⟩ ((down a).2 - (up a).2)) (up a).2

/-- The result below `2^-13` without the correction of `x^4/24`. -/
def bare (a : W) : W := (asif_df_2prod (significand a) (significand a)).hi +
  (((2#32 * ((a >>> 23) - 127#32)) - 1#32) <<< 23)

theorem near_accepts : point 26 (patch47.lo + 219) near = true := by decide +kernel
theorem near_needs_low_word : point 26 (patch47.lo + 219) plain = false := by decide +kernel
theorem far_accepts : point 23 (span7.lo + 5) middle = true := by decide +kernel
theorem far_needs_low_word : point 23 (span7.lo + 5) lossy = false := by decide +kernel
/-- Below 36 the second exponential matters. -/
theorem far_needs_both : point 23 (span7.lo + 5) top = false := by decide +kernel
theorem point_rejects : (point 23 (span7.lo + 5) (fun x => middle x + 1#32) ||
    point 23 (span7.lo + 5) (fun x => middle x - 1#32)) = false := by decide +kernel
/-- `x^2/2` is a rounding midpoint here, and `x^4/24` decides. -/
theorem low_accepts : point 37 (2^23 + 2^11) low = true := by decide +kernel
theorem low_needs_correction : point 37 (2^23 + 2^11) bare = false := by decide +kernel

/-! The table of hard cases. -/

/-- The arithmetic alone is wrong on every entry of the table. -/
theorem hard_inputs_are_wrong : (hardWords.all fun x => !hardOk (x &&& 0x7fffffff#32) (outcome (x &&& 0x7fffffff#32))) =
    true := by decide +kernel

/-- An entry may not be one unit off. -/
theorem hard_rejects : (ASIF_HARD_COSHM1.all fun l => let x := at1 l 0#32 &&& 0x7fffffff#32
    hardOk x (at1 l 1#32) && !hardOk x (at1 l 1#32 + 1#32) && !hardOk x (at1 l 1#32 - 1#32)) = true := by decide +kernel

/-! The error analysis needs every low word and every coefficient. -/

/-- Drop the low part of `1/24`. -/
def lostLow : Op → Op
  | .const 0xb0aaaaab#32 => .const 0#32
  | op => op

/-- Change the coefficient `1/8!` by 256 units in the last place. -/
def wrongCoefficient : Op → Op
  | .const 0x37d00d01#32 => .const 0x37d00e01#32
  | op => op

/-- The check of `analysis'`, with another gap. -/
noncomputable def bound (p : List Op) (gap : Nat) : Bool :=
  check (2^90) p (start 156 132) (close (2^90) (gap*2^106) (2^160*60/100) 49 51 52 coeffs)

theorem error_accepts : bound program 190 = true := by decide +kernel
theorem error_needs_low_part : bound (program.map lostLow) 190 = false := by decide +kernel
theorem error_needs_coefficient : bound (program.map wrongCoefficient) 190 = false := by decide +kernel
theorem error_bound_is_needed : bound program 48 = false := by decide +kernel

/-! The ends of the branches are sharp: `2^-75 * sqrt 2` is the first input with a positive result. -/

theorem ends_are_sharp : as_if_coshm1f_cr 0x42b2d4fc#32 = 0x7f7fffec#32 ∧
    as_if_coshm1f_cr 0x42b2d4fd#32 = 0x7f800000#32 ∧ as_if_coshm1f_cr 0xc2b2d4fd#32 = 0x7f800000#32 ∧
    as_if_coshm1f_cr 0x1a3504f3#32 = 0#32 ∧ as_if_coshm1f_cr 0x1a3504f4#32 = 1#32 := by decide +kernel

end AsIf.Coshm1
