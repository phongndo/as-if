import AsIf.MathCore.SinhOverBranch
import AsIf.MathCore.SinhOverNear

/-!
The checks behind `sinh_over_xf` reject wrong facts. Each case is one of the real computations with
one thing changed, next to the unchanged one.
-/

namespace AsIf.SinhOver
open Program Model MathCore Real32 EFT EFT.Lane Grid Hyp AsIf.Quot
open AsIf.Exp (wordOf)

set_option maxRecDepth 100000
set_option Elab.async false

/-! Every sweep engine needs each exception, and the right one. -/

noncomputable def cellWith (r : Quot.Span) (i : Nat) (skip : List Nat) : Bool := Quot.Span.part { r with skip := skip } sinhOver i 1

theorem step_accepts : cellWith span12 12 span12.skip = true := by decide +kernel
theorem step_needs_exception : cellWith span12 12 (span12.skip.erase 276929) = false := by decide +kernel
theorem step_needs_right_exception : cellWith span12 12 (276930 :: span12.skip.erase 276929) = false := by decide +kernel
theorem free_accepts : cellWith span2 38 span2.skip = true := by decide +kernel
theorem free_needs_exception : cellWith span2 38 (span2.skip.erase 6898831) = false := by decide +kernel
theorem free_needs_right_exception : cellWith span2 38 (6898832 :: span2.skip.erase 6898831) = false := by decide +kernel

/-- Five inputs around an exception of a patch. -/
noncomputable def aroundWith (skip : List Nat) : Bool :=
  Quot.Patch.swept { patch6 with lo := patch6.lo+7221537, hi := patch6.lo+7221542, skip := skip } sinhOver

theorem patch_accepts : aroundWith [2] = true := by decide +kernel
theorem patch_needs_exception : aroundWith [] = false := by decide +kernel
theorem patch_needs_right_exception : aroundWith [1] = false := by decide +kernel

/-! The quotient of a cell or of a patch. -/

/-- The accuracy of a quotient with `n` coefficients, held against the precision `p`. -/
noncomputable def accurate (x : Piece) (n p : Nat) : Bool := x.test (fun _ => true) n p 1 0

/-- The quotients have as many coefficients as they need. -/
theorem quotient_needs_terms : (accurate (Quot.Span.piece span12 sinhOver span12.c0) span12.n span12.p &&
    !accurate (Quot.Span.piece { span12 with n := 5 } sinhOver span12.c0) 5 span12.p &&
    accurate (Quot.Patch.piece patch6 sinhOver) patch6.n patch6.p &&
    !accurate (Quot.Patch.piece { patch6 with n := 1 } sinhOver) 1 patch6.p) = true := by decide +kernel

/-! The facts about the ranges. -/

/-- A span must cover its inputs: neither the first nor the last cell may be missing. -/
theorem span_needs_every_cell : (span12.sound sinhOver &&
    !Quot.Span.sound { span12 with c0 := span12.c0+1, count := span12.count-1 } sinhOver &&
    !Quot.Span.sound { span12 with count := span12.count-1 } sinhOver) = true := by decide +kernel

/-- The binade of the values must be the right one, at both ends. -/
theorem binade_is_checked : (span12.ok sinhOver && !Quot.Span.ok { span12 with K := span12.K+1 } sinhOver &&
    !Quot.Span.ok { span12 with K := span12.K-1 } sinhOver && patch6.ok sinhOver &&
    !Quot.Patch.ok { patch6 with K := patch6.K+1 } sinhOver && !Quot.Patch.ok { patch6 with K := patch6.K-1 } sinhOver) = true := by
  decide +kernel

/-- No range may be missing. -/
theorem every_range_is_needed :
    (covers ((spans.filter fun r => r.g == 19).map fun r => (r.lo, r.hi)) (2^23) (last 19) &&
    !covers (((spans.filter fun r => r.g == 19).eraseIdx 1).map fun r => (r.lo, r.hi)) (2^23) (last 19)) = true := by
  decide +kernel

/-- A smaller separation than the error bound needs does not fit, nor does a coarser quotient. -/
theorem separation_is_checked : (spanFits span12 && !spanFits { span12 with r1 := span12.r1-1 } &&
    !spanFits { span12 with p := span12.p-1 } && patchFits patch6 && !patchFits { patch6 with r1 := patch6.r1-1 }) = true := by
  decide +kernel

/-! The point checks notice one unit in the last place and every lost part. -/

noncomputable def point (g : Nat) (s : Int) (f : W → W) : Bool :=
  Quot.pointOk sinhOver hardWords (fun x ok => ok (f x)) g s

/-- The result between `1/2` and 20 without the low word of `e^-a`. -/
def lossy (a : W) : W := shared (Coshm1.minus (core a).1 ⟨(core (fneg a)).1.hi, 0#32⟩ ((core (fneg a)).2 - (core a).2)) a (core a).2

/-- The result from 20 on without the low word of `e^a`. -/
def cut (a : W) : W := shared ⟨(core a).1.hi, 0#32⟩ a (core a).2

theorem middle_accepts : point 23 (span2.lo + 1043808) middle = true := by decide +kernel
theorem middle_needs_low_word : point 23 (span2.lo + 1043808) lossy = false := by decide +kernel
/-- Below 20 the second exponential matters. -/
theorem middle_needs_both : point 23 (span2.lo + 1043808) top = false := by decide +kernel
theorem top_accepts : point 18 (span47.lo + 77795) top = true := by decide +kernel
theorem top_needs_low_word : point 18 (span47.lo + 77795) cut = false := by decide +kernel
theorem near_accepts : point 30 (patch6.lo + 4437664) near = true := by decide +kernel
theorem point_rejects : (point 30 (patch6.lo + 4437664) (fun x => near x + 1#32) ||
    point 30 (patch6.lo + 4437664) (fun x => near x - 1#32) || point 23 (span2.lo + 1043808) (fun x => middle x + 1#32) ||
    point 23 (span2.lo + 1043808) (fun x => middle x - 1#32)) = false := by decide +kernel

/-! The table of hard cases. -/

/-- The arithmetic alone is wrong on every entry of the table. -/
theorem hard_inputs_are_wrong : (hardMags.all fun x => !hardOk x (outcome x)) = true := by decide +kernel

/-- An entry may not be one unit off. -/
theorem hard_rejects : (ASIF_HARD_SINH_OVER_X.all fun l => let x := at1 l 0#32 &&& 0x7fffffff#32
    hardOk x (at1 l 1#32) && !hardOk x (at1 l 1#32 + 1#32) && !hardOk x (at1 l 1#32 - 1#32)) = true := by decide +kernel

/-! The error analysis needs every low word and every coefficient. -/

/-- Drop the low part of `1/6`. -/
def lostLow : Op → Op
  | .const 0xb1aaaaab#32 => .const 0#32
  | op => op

/-- Change the coefficient of `x^8` by about `2^-14` of itself. -/
def wrongCoefficient : Op → Op
  | .const 0x3638ef1d#32 => .const 0x3638f11d#32
  | op => op

/-- The check of `analysis`, with another gap. -/
noncomputable def bound (p : List Op) (gap : Nat) : Bool :=
  check (2^90) p (start 158 134) (close (2^90) (gap*2^106) (2^160*105/100) 71 73 74 coeffs)

theorem error_accepts : bound program 190 = true := by decide +kernel
theorem error_needs_low_part : bound (program.map lostLow) 190 = false := by decide +kernel
theorem error_needs_coefficient : bound (program.map wrongCoefficient) 190 = false := by decide +kernel
theorem error_bound_is_tight : bound program 170 = false := by decide +kernel

/-! The ends are sharp. -/

theorem limit_is_sharp : positive (sinhOver.mix 17 (limit - 1) ((2^20+1)*2^108) 0) ⟨1, 0, 0⟩ 17 (limit - 1) = false := by
  decide +kernel

theorem ends_are_sharp : as_if_sinh_over_xf_cr 0x42bbeaed#32 = 0x7f7fffc2#32 ∧
    as_if_sinh_over_xf_cr 0x42bbeaee#32 = 0x7f800000#32 := by decide +kernel

end AsIf.SinhOver
