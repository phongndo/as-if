import AsIf.MathCore.SigmoidDerivBranch
import AsIf.MathCore.SigmoidDerivFar

/-!
The checks behind `sigmoid_derivf` reject wrong facts. Each case is one of the real computations with
one thing changed, next to the unchanged one.
-/

namespace AsIf.SigmoidDeriv
open MathCore Real32 EFT EFT.Lane Grid Hyp AsIf.Quot
open AsIf.Exp (wordOf)

set_option maxRecDepth 100000
set_option Elab.async false

/-! Every sweep engine needs each exception, and the right one. -/

noncomputable def cellWith (r : Quot.Span) (i : Nat) (skip : List Nat) : Bool := Quot.Span.part { r with skip := skip } (slope 0) i 1

theorem step_accepts : cellWith span14 11 span14.skip = true := by decide +kernel
theorem step_needs_exception : cellWith span14 11 (span14.skip.erase 247045) = false := by decide +kernel
theorem step_needs_right_exception : cellWith span14 11 (247046 :: span14.skip.erase 247045) = false := by decide +kernel
theorem free_accepts : cellWith span4 15 span4.skip = true := by decide +kernel
theorem free_needs_exception : cellWith span4 15 (span4.skip.erase 1396510) = false := by decide +kernel
theorem free_needs_right_exception : cellWith span4 15 (1396511 :: span4.skip.erase 1396510) = false := by decide +kernel

/-- Five inputs around an exception of a patch. -/
noncomputable def aroundWith (skip : List Nat) : Bool :=
  Quot.Patch.swept { patch9 with lo := patch9.lo+329880, hi := patch9.lo+329885, skip := skip } (slope 0)

theorem patch_accepts : aroundWith [2] = true := by decide +kernel
theorem patch_needs_exception : aroundWith [] = false := by decide +kernel
theorem patch_needs_right_exception : aroundWith [1] = false := by decide +kernel

/-! The quotient of a cell or of a patch. -/

/-- The accuracy of a quotient with `n` coefficients, held against the precision `p`. -/
noncomputable def accurate (x : Piece) (n p : Nat) : Bool := x.test (fun _ => true) n p 1 0

/-- The quotients have as many coefficients as they need. -/
theorem quotient_needs_terms : (accurate (Quot.Span.piece span14 (slope 0) span14.c0) span14.n span14.p &&
    !accurate (Quot.Span.piece { span14 with n := 5 } (slope 0) span14.c0) 5 span14.p &&
    accurate (Quot.Patch.piece patch9 (slope 0)) patch9.n patch9.p &&
    !accurate (Quot.Patch.piece { patch9 with n := 2 } (slope 0)) 2 patch9.p) = true := by decide +kernel

/-! The facts about the ranges. -/

/-- A span must cover its inputs: neither the first nor the last cell may be missing. -/
theorem span_needs_every_cell : (span14.sound (slope 0) &&
    !Quot.Span.sound { span14 with c0 := span14.c0+1, count := span14.count-1 } (slope 0) &&
    !Quot.Span.sound { span14 with count := span14.count-1 } (slope 0)) = true := by decide +kernel

/-- The binade of the values must be the right one, at both ends. -/
theorem binade_is_checked : (span14.ok (slope 0) && !Quot.Span.ok { span14 with K := span14.K+1 } (slope 0) &&
    !Quot.Span.ok { span14 with K := span14.K-1 } (slope 0) && patch9.ok (slope 0) &&
    !Quot.Patch.ok { patch9 with K := patch9.K+1 } (slope 0) && !Quot.Patch.ok { patch9 with K := patch9.K-1 } (slope 0)) = true := by
  decide +kernel

/-- No range may be missing. -/
theorem every_range_is_needed :
    (covers ((spans.filter fun r => r.g == 19).map fun r => (r.lo, r.hi)) (2^23) (last 19) &&
    !covers (((spans.filter fun r => r.g == 19).eraseIdx 1).map fun r => (r.lo, r.hi)) (2^23) (last 19)) = true := by
  decide +kernel

/-- A smaller separation than the error bound needs does not fit, nor does a coarser quotient. -/
theorem separation_is_checked : (spanFits span14 && !spanFits { span14 with r1 := span14.r1-1 } &&
    !spanFits { span14 with p := span14.p-1 } && patchFits patch9 && !patchFits { patch9 with r1 := patch9.r1-1 }) = true := by
  decide +kernel

/-! The point checks notice one unit in the last place and every lost part. -/

noncomputable def point (g : Nat) (s : Int) (f : W → W) : Bool :=
  Quot.pointOk (slope 0) hardWords (fun x ok => ok (f x)) g s

/-- The result below 36 without the low word of the denominator. -/
def lossy (a : W) : W :=
  let r := core (fneg a)
  let d : DF := ⟨(under r.1 r.2).hi, 0#32⟩
  asif_mc_scale_df_pow2 (asif_df_div r.1 (asif_df_mul d d)) (r.2 + 0#32)

/-- The result from 36 on without the low word of the core. That word matters where the result is subnormal. -/
def cut (a : W) : W := asif_mc_scale_df_pow2 ⟨(core (fneg a)).1.hi, 0#32⟩ ((core (fneg a)).2 + 0#32)

theorem middle_accepts : point 22 (span4.lo + 56120) outcome = true := by decide +kernel
theorem middle_needs_low_word : point 22 (span4.lo + 56120) lossy = false := by decide +kernel
/-- Below 36 the denominator matters. -/
theorem middle_needs_denominator : point 22 (span4.lo + 56120) (fun a => tail (fneg a) 0#32) = false := by decide +kernel
theorem tail_accepts : point 17 (span134.lo + 19995) outcome = true := by decide +kernel
theorem tail_needs_low_word : point 17 (span134.lo + 19995) cut = false := by decide +kernel
theorem point_rejects : (point 22 (span4.lo + 56120) (fun x => outcome x + 1#32) ||
    point 22 (span4.lo + 56120) (fun x => outcome x - 1#32) || point 17 (span134.lo + 19995) (fun x => outcome x + 1#32) ||
    point 17 (span134.lo + 19995) (fun x => outcome x - 1#32)) = false := by decide +kernel

/-! The table of hard cases. -/

/-- The arithmetic alone is wrong on every entry of the table. -/
theorem hard_inputs_are_wrong : (hardMags.all fun x => !hardOk x (outcome x)) = true := by decide +kernel

/-- An entry may not be one unit off. -/
theorem hard_rejects : (ASIF_HARD_SIGMOID_DERIV.all fun l => let x := at1 l 0#32 &&& 0x7fffffff#32
    hardOk x (at1 l 1#32) && !hardOk x (at1 l 1#32 + 1#32) && !hardOk x (at1 l 1#32 - 1#32)) = true := by decide +kernel

/-! The ends are sharp. -/

theorem limit_is_sharp : positive ⟨1, 0, 0⟩ (neg ((slope 0).mix 17 (limit - 1) (2^20 - 1) 170)) 17 (limit - 1) = false := by
  decide +kernel

theorem ends_are_sharp : as_if_sigmoid_derivf_cr 0x39b504f3#32 = 0x3e800000#32 ∧
    as_if_sigmoid_derivf_cr 0x39b504f4#32 = 0x3e7fffff#32 ∧
    as_if_sigmoid_derivf_cr 0x42cff1b4#32 = 0x00000001#32 ∧
    as_if_sigmoid_derivf_cr 0x42cff1b5#32 = 0x00000000#32 := by decide +kernel

end AsIf.SigmoidDeriv
