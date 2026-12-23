import AsIf.MathCore.TanhOverBranch
import AsIf.MathCore.TanhOverNear

/-!
The checks behind `tanh_over_xf` reject wrong facts. Each case is one of the real computations with
one thing changed, next to the unchanged one.
-/

namespace AsIf.TanhOver
open Program Model MathCore Real32 EFT EFT.Lane Grid Hyp AsIf.Quot
open AsIf.Exp (wordOf)

set_option maxRecDepth 100000
set_option Elab.async false

/-! Every sweep engine needs each exception, and the right one. -/

noncomputable def cellWith (r : Quot.Span) (i : Nat) (skip : List Nat) : Bool := Quot.Span.part { r with skip := skip } tanhOver i 1

theorem step_accepts : cellWith span8 12 span8.skip = true := by decide +kernel
theorem step_needs_exception : cellWith span8 12 (span8.skip.erase 281212) = false := by decide +kernel
theorem step_needs_right_exception : cellWith span8 12 (281213 :: span8.skip.erase 281212) = false := by decide +kernel
theorem free_accepts : cellWith span2 25 span2.skip = true := by decide +kernel
theorem free_needs_exception : cellWith span2 25 (span2.skip.erase 4539220) = false := by decide +kernel
theorem free_needs_right_exception : cellWith span2 25 (4539221 :: span2.skip.erase 4539220) = false := by decide +kernel

/-- Five inputs around an exception of a patch. -/
noncomputable def aroundWith (skip : List Nat) : Bool :=
  Quot.Patch.swept { patch9 with lo := patch9.lo+901812, hi := patch9.lo+901817, skip := skip } tanhOver

theorem patch_accepts : aroundWith [2] = true := by decide +kernel
theorem patch_needs_exception : aroundWith [] = false := by decide +kernel
theorem patch_needs_right_exception : aroundWith [1] = false := by decide +kernel

/-! The quotient of a cell or of a patch. -/

/-- The accuracy of a quotient with `n` coefficients, held against the precision `p`. -/
noncomputable def accurate (x : Piece) (n p : Nat) : Bool := x.test (fun _ => true) n p 1 0

/-- The quotients have as many coefficients as they need. -/
theorem quotient_needs_terms : (accurate (Quot.Span.piece span8 tanhOver span8.c0) span8.n span8.p &&
    !accurate (Quot.Span.piece { span8 with n := 6 } tanhOver span8.c0) 6 span8.p &&
    accurate (Quot.Patch.piece patch9 tanhOver) patch9.n patch9.p &&
    !accurate (Quot.Patch.piece { patch9 with n := 14 } tanhOver) 14 patch9.p) = true := by decide +kernel

/-! The facts about the ranges. -/

/-- A span must cover its inputs: neither the first nor the last cell may be missing. -/
theorem span_needs_every_cell : (span8.sound tanhOver &&
    !Quot.Span.sound { span8 with c0 := span8.c0+1, count := span8.count-1 } tanhOver &&
    !Quot.Span.sound { span8 with count := span8.count-1 } tanhOver) = true := by decide +kernel

/-- The binade of the values must be the right one, at both ends. -/
theorem binade_is_checked : (span8.ok tanhOver && !Quot.Span.ok { span8 with K := span8.K+1 } tanhOver &&
    !Quot.Span.ok { span8 with K := span8.K-1 } tanhOver && patch9.ok tanhOver &&
    !Quot.Patch.ok { patch9 with K := patch9.K+1 } tanhOver && !Quot.Patch.ok { patch9 with K := patch9.K-1 } tanhOver) = true := by
  decide +kernel

/-- No range may be missing. -/
theorem every_range_is_needed :
    (covers ((spans.filter fun r => r.g == 22).map fun r => (r.lo, r.hi)) (2^23) (last 22) &&
    !covers (((spans.filter fun r => r.g == 22).eraseIdx 1).map fun r => (r.lo, r.hi)) (2^23) (last 22)) = true := by
  decide +kernel

/-- A smaller separation than the error bound needs does not fit, nor does a coarser quotient. -/
theorem separation_is_checked : (spanFits span8 && !spanFits { span8 with r1 := span8.r1-1 } &&
    !spanFits { span8 with p := span8.p-1 } && patchFits patch9 && !patchFits { patch9 with r1 := patch9.r1-1 }) = true := by
  decide +kernel

/-! The point checks notice one unit in the last place and every lost part. -/

noncomputable def point (g : Nat) (s : Int) (f : W → W) : Bool :=
  Quot.pointOk tanhOver hardWords (fun x ok => ok (f x)) g s

/-- The result between `1/4` and 20 without the low word of the exponential. -/
def lossy (a : W) : W :=
  let n := core (fmul (fneg 0x40000000#32) a)
  fadd (ratio ⟨n.1.hi, 0#32⟩ n.2 a).hi (ratio ⟨n.1.hi, 0#32⟩ n.2 a).lo

/-- The result between `1/4` and 20 without the low word of `1 + e^-2a`. -/
def coarse (a : W) : W :=
  let n := core (fmul (fneg 0x40000000#32) a)
  let r := asif_df_div (less n.1 n.2) (asif_df_mul_f ⟨(SigmoidDeriv.under n.1 n.2).hi, 0#32⟩ a)
  fadd r.hi r.lo

theorem middle_accepts : point 23 (span2.lo + 341714) middle = true := by decide +kernel
theorem middle_needs_low_word : point 23 (span2.lo + 341714) lossy = false := by decide +kernel
theorem middle_needs_denominator : point 23 (span2.lo + 341714) coarse = false := by decide +kernel
/-- Below 20 the exponential matters. -/
theorem middle_needs_exponential : (point 20 (span8.lo + 281212) middle && !point 20 (span8.lo + 281212) top) = true := by
  decide +kernel
theorem near_accepts : point 27 (patch9.lo + 901814) near = true := by decide +kernel
theorem point_rejects : (point 27 (patch9.lo + 901814) (fun x => near x + 1#32) ||
    point 27 (patch9.lo + 901814) (fun x => near x - 1#32) || point 23 (span2.lo + 341714) (fun x => middle x + 1#32) ||
    point 23 (span2.lo + 341714) (fun x => middle x - 1#32)) = false := by decide +kernel

/-! The table of hard cases. -/

/-- The arithmetic alone is wrong on every entry of the table. -/
theorem hard_inputs_are_wrong : (hardMags.all fun x => !hardOk x (outcome x)) = true := by decide +kernel

/-- An entry may not be one unit off. -/
theorem hard_rejects : (ASIF_HARD_TANH_OVER_X.all fun l => let x := at1 l 0#32 &&& 0x7fffffff#32
    hardOk x (at1 l 1#32) && !hardOk x (at1 l 1#32 + 1#32) && !hardOk x (at1 l 1#32 - 1#32)) = true := by decide +kernel

/-! The error analysis needs every low word and every coefficient. -/

/-- Drop the low part of `1/3`. -/
def lostLow : Op → Op
  | .const 0x322aaaab#32 => .const 0#32
  | op => op

/-- Change the last bit of `17/315`. -/
def wrongCoefficient : Op → Op
  | .const 0xbd5d0dd1#32 => .const 0xbd5d0dd2#32
  | op => op

/-- The check of `analysis`, with another gap. -/
noncomputable def bound (p : List Op) (gap : Nat) : Bool :=
  check (2^90) p (start 154 130) (closeNeg (2^90) (gap*2^106) (2^160*103/100) 71 73 74 coeffs false)

theorem error_accepts : bound program 200 = true := by decide +kernel
theorem error_needs_low_part : bound (program.map lostLow) 200 = false := by decide +kernel
theorem error_needs_coefficient : bound (program.map wrongCoefficient) 200 = false := by decide +kernel
theorem error_bound_is_needed : bound program 8 = false := by decide +kernel

end AsIf.TanhOver
