import AsIf.MathCore.SinhBranch
import AsIf.MathCore.SinhNear

/-!
The checks behind `sinhf` reject wrong facts. Each case is one of the real computations with
one thing changed, next to the unchanged one.
-/

namespace AsIf.Sinh
open Program MathCore Real32 EFT EFT.Lane Hyp Model
open AsIf.Exp (wordOf)

set_option maxRecDepth 100000
set_option Elab.async false

/-! Every sweep engine needs each exception, and the right one. -/

noncomputable def cellWith (r : Span) (i : Nat) (skip : List Nat) : Bool :=
  Span.part { r with skip := skip } i 1

theorem step_accepts : cellWith span6 0 [17795, 60640] = true := by decide +kernel
theorem step_needs_exception : cellWith span6 0 [60640] = false := by decide +kernel
theorem step_needs_right_exception : cellWith span6 0 [17796, 60640] = false := by decide +kernel

/-- Five inputs around an exception of a patch. -/
noncomputable def pointWith (skip : List Nat) : Bool :=
  Patch.swept { patch3 with lo := patch3.lo+335894, hi := patch3.lo+335899, skip := skip }

theorem patch_accepts : pointWith [2] = true := by decide +kernel
theorem patch_needs_exception : pointWith [] = false := by decide +kernel
theorem patch_needs_right_exception : pointWith [1] = false := by decide +kernel

/-- The cell of the last run that holds its first exception. -/
noncomputable def topWith (skip : List Nat) : Bool := Exp.Run.part { topRun with skip := skip } 4 1

theorem top_accepts : topWith [13942] = true := by decide +kernel
theorem top_needs_exception : topWith [] = false := by decide +kernel

/-! The facts about the ranges. -/

/-- A span must cover its inputs: neither the first nor the last cell may be missing. -/
theorem span_needs_every_cell : (span6.sound &&
    !Span.sound { span6 with c0 := span6.c0+1, count := span6.count-1 } &&
    !Span.sound { span6 with count := span6.count-1 }) = true := by decide +kernel

/-- The binade of the values must be the right one, at both ends. -/
theorem binade_is_checked : (span6.ok && !Span.ok { span6 with K := span6.K+1 } &&
    !Span.ok { span6 with K := span6.K-1 } && !Span.ok { span6 with hi := span6.hi+1000 } &&
    patch3.ok && !Patch.ok { patch3 with K := patch3.K+1 } &&
    !Patch.ok { patch3 with K := patch3.K-1 }) = true := by decide +kernel

/-- No range may be missing. -/
theorem every_range_is_needed :
    (covers ((spans.filter fun r => r.g == 19).map fun r => (r.lo, r.hi)) (first 19) (last 19) &&
    !covers (((spans.filter fun r => r.g == 19).eraseIdx 1).map fun r => (r.lo, r.hi)) (first 19) (last 19)) = true := by
  decide +kernel

/-- A smaller separation than the error bound needs does not fit. -/
theorem separation_is_checked : (spanFits span6 && !spanFits { span6 with r1 := span6.r1-1 } &&
    patchFits patch3 && !patchFits { patch3 with rel := patch3.rel-1 }) = true := by decide +kernel

/-! The point checks notice one unit in the last place and every lost low word. -/

noncomputable def point (r : Span) (i : Nat) (f : W → W) : Bool :=
  pointOk ⟨1, -1, 0⟩ 2 hardWords (fun x ok => ok (f x)) r.g (r.lo + i)

/-- The result for `a ≤ 1/2` without the low word of `sinh a - a`. -/
def plain (a : W) : W := fadd a (delta a).hi

/-- The result elsewhere without the low word of the reciprocal. -/
def lossy (a : W) : W := asif_mc_scale_df_pow2
  (asif_df_add (core a).1 ⟨(flip true (core a).1 (core a).2).hi, 0#32⟩) ((core a).2 - 1#32)

theorem near_accepts : point span0 54672 near = true := by decide +kernel
theorem near_needs_low_word : point span0 54672 plain = false := by decide +kernel
theorem far_accepts : point span4 312139 (both true) = true := by decide +kernel
theorem far_needs_low_word : point span4 312139 lossy = false := by decide +kernel
/-- Below 18 the reciprocal matters, and its sign tells `sinh` from `cosh`. -/
theorem far_needs_reciprocal : (point span4 312139 top || point span4 312139 (both false)) = false := by decide +kernel
theorem point_rejects : (point span4 312139 (fun x => both true x + 1#32) ||
    point span4 312139 (fun x => both true x - 1#32)) = false := by decide +kernel

/-- One point of the last run, for both functions. -/
noncomputable def topPoint (f : W → W) : Bool :=
  bothBetween topRun.g (topRun.lo + 13942) (f (wordOf topRun.g (topRun.lo + 13942))).toNat

theorem top_point_accepts : topPoint top = true := by decide +kernel
theorem top_point_rejects : (topPoint (fun x => top x + 1#32) || topPoint (fun x => top x - 1#32)) = false := by
  decide +kernel

/-! The table of hard cases. -/

/-- The arithmetic alone is wrong on every entry of the table. -/
theorem hard_inputs_are_wrong : (hardWords.all fun x => !hardOk x (outcome x)) = true := by decide +kernel

/-- An entry may not be one unit off, or have the other sign. -/
theorem hard_rejects : (ASIF_HARD_SINH.all fun l => hardOk (at1 l 0#32) (at1 l 1#32) &&
    !hardOk (at1 l 0#32) (at1 l 1#32 + 1#32) && !hardOk (at1 l 0#32) (at1 l 1#32 - 1#32) &&
    !hardOk (at1 l 0#32) (at1 l 1#32 ^^^ 0x80000000#32)) = true := by decide +kernel

/-! The error analysis needs every low word and every coefficient. -/

/-- Drop the low part of `1/6`. -/
def lostLow : Op → Op
  | .const 0xb1aaaaab#32 => .const 0#32
  | op => op

/-- Change the last bit of the coefficient of `x^9`. -/
def wrongCoefficient : Op → Op
  | .const 0x3638ef1d#32 => .const 0x3638ef1e#32
  | op => op

/-- The check of `analysis'`, with another gap. -/
noncomputable def bound (p : List Op) (gap : Nat) : Bool :=
  check (2^90) p (start 156 132) (close (2^90) (gap*2^106) (2^160*18/100) 53 56 57 coeffs)

theorem error_needs_low_part : bound (program.map lostLow) 70 = false := by decide +kernel
theorem error_needs_coefficient : bound (program.map wrongCoefficient) 70 = false := by decide +kernel
theorem error_bound_is_tight : bound program 60 = false := by decide +kernel

/-! The ends of the branches are sharp, and just above the first one the result is not `x`. -/

theorem ends_are_sharp : (as_if_sinhf_cr 0x42b2d4fc#32).toNat < 0x7f800000 ∧
    as_if_sinhf_cr 0x42b2d4fd#32 = 0x7f800000#32 ∧ as_if_sinhf_cr 0xc2b2d4fd#32 = 0xff800000#32 ∧
    as_if_sinhf_cr 0x39ffffff#32 = 0x3a000000#32 := by decide +kernel

end AsIf.Sinh
