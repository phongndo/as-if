import AsIf.MathCore.Expm1Branch
import AsIf.MathCore.Expm1Near

/-!
The checks behind `expm1f` reject wrong facts. Each case is one of the real computations with
one thing changed, next to the unchanged one.
-/

namespace AsIf.Expm1
open Program MathCore Real32 EFT EFT.Lane Hyp

set_option maxRecDepth 100000
set_option Elab.async false

/-! Both sweep engines need each exception, and the right one. -/

noncomputable def cellWith (r : Span) (i : Nat) (skip : List Nat) : Bool :=
  Span.part { r with skip := skip } i 1

theorem step_accepts : cellWith span25 1 [30820] = true := by decide +kernel
theorem step_needs_exception : cellWith span25 1 [] = false := by decide +kernel
theorem step_needs_right_exception : cellWith span25 1 [30821] = false := by decide +kernel

/-- Five inputs around the exception of a patch. -/
noncomputable def pointWith (skip : List Nat) : Bool :=
  Patch.swept { patch3 with lo := patch3.lo+3474673, hi := patch3.lo+3474678, skip := skip }

theorem patch_accepts : pointWith [2] = true := by decide +kernel
theorem patch_needs_exception : pointWith [] = false := by decide +kernel
theorem patch_needs_right_exception : pointWith [1] = false := by decide +kernel

/-! The facts about the ranges. -/

/-- A span must cover its inputs: neither the first nor the last cell may be missing. -/
theorem span_needs_every_cell : (span25.sound &&
    !Span.sound { span25 with c0 := span25.c0+1, count := span25.count-1 } &&
    !Span.sound { span25 with count := span25.count-1 }) = true := by decide +kernel

/-- The binade of the values must be the right one, at both ends. -/
theorem binade_is_checked : (span25.ok && !Span.ok { span25 with K := span25.K+1 } &&
    !Span.ok { span25 with K := span25.K-1 } && !Span.ok { span25 with hi := span25.hi+1000 } &&
    patch86.ok && !Patch.ok { patch86 with K := patch86.K+1 } &&
    !Patch.ok { patch86 with K := patch86.K-1 }) = true := by decide +kernel

/-- No range may be missing. -/
theorem every_range_is_needed :
    (covers ((spanEnds 19 false).map fun r => (r.lo, r.hi)) (2^23) (2^24) &&
    !covers (((spanEnds 19 false).eraseIdx 5).map fun r => (r.lo, r.hi)) (2^23) (2^24)) = true := by
  decide +kernel

/-- A smaller separation than the error bound needs does not fit. -/
theorem separation_is_checked : (spanFits span25 && !spanFits { span25 with r1 := span25.r1-1 } &&
    patchFits patch86 && !patchFits { patch86 with rel := patch86.rel-1 }) = true := by decide +kernel

/-! The point checks notice one unit in the last place, and the kind of the last rounding. -/

noncomputable def point (f : W → W) : Bool :=
  pointOk ⟨1, 0, -1⟩ 1 hardWords (fun x ok => ok (f x)) 47 (8388608 + 3474675)

/-- The result for `|x| ≤ 1/4` with the usual rounding in place of the rounding to odd. -/
def plain (x : W) : W :=
  let s := asif_df_2sum x (delta x).hi
  fadd s.hi (fadd s.lo (delta x).lo)

theorem point_accepts : point near = true := by decide +kernel
theorem point_needs_odd : point plain = false := by decide +kernel
theorem point_rejects : (point (fun x => near x + 1#32) || point (fun x => near x - 1#32)) = false := by
  decide +kernel

/-! The table of hard cases. -/

/-- The arithmetic alone is wrong on every entry of the table. -/
theorem hard_inputs_are_wrong : (hardWords.all fun x => !hardOk x (outcome x)) = true := by decide +kernel

/-- An entry may not be one unit off, or have the other sign. -/
theorem hard_rejects : (ASIF_HARD_EXPM1.all fun l => hardOk (at1 l 0#32) (at1 l 1#32) &&
    !hardOk (at1 l 0#32) (at1 l 1#32 + 1#32) && !hardOk (at1 l 0#32) (at1 l 1#32 - 1#32) &&
    !hardOk (at1 l 0#32) (at1 l 1#32 ^^^ 0x80000000#32)) = true := by decide +kernel

/-! The error analysis needs every low word and every coefficient. -/

/-- Drop the low part of `1/6`. -/
def lostLow : Op → Op
  | .const 0xb1aaaaab#32 => .const 0#32
  | op => op

/-- Change the last bit of the coefficient of `x^8`. -/
def wrongCoefficient : Op → Op
  | .const 0x37d00d01#32 => .const 0x37d00d02#32
  | op => op

/-- The check of `analysis`, with another gap. -/
noncomputable def bound (p : List Op) (gap : Nat) : Bool :=
  check (2^90) p (start 158 0) (close (2^90) (gap*2^108) (2^160*55/100) 114 117 118 coeffs)

theorem error_needs_low_part : bound (program.map lostLow) 62 = false := by decide +kernel
theorem error_needs_coefficient : bound (program.map wrongCoefficient) 62 = false := by decide +kernel
theorem error_bound_is_tight : bound program 61 = false := by decide +kernel

/-! The ends of the branches are sharp. -/

theorem ends_are_sharp : as_if_expm1f_cr 0x42b17217#32 = 0x7f7fff84#32 ∧
    as_if_expm1f_cr 0xc18aa122#32 = 0xbf7fffff#32 ∧ as_if_expm1f_cr 0xc18aa123#32 = 0xbf800000#32 ∧
    as_if_expm1f_cr 0x33800000#32 = 0x33800000#32 := by decide +kernel

end AsIf.Expm1
