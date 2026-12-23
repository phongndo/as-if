import AsIf.MathCore.TanhfBranch
import AsIf.MathCore.TanhfNear

/-!
The checks behind `tanhf` reject wrong facts. Each case is one of the real computations with
one thing changed, next to the unchanged one.
-/

namespace AsIf.Tanhf
open Program Model MathCore Real32 EFT EFT.Lane Grid Hyp AsIf.Quot
open AsIf.Exp (wordOf)

set_option maxRecDepth 100000
set_option Elab.async false

/-! Every sweep engine needs each exception, and the right one. -/

noncomputable def cellWith (r : Quot.Span) (i : Nat) (skip : List Nat) : Bool := Quot.Span.part { r with skip := skip } tanhKind i 1

theorem step_accepts : cellWith span7 2 span7.skip = true := by decide +kernel
theorem step_needs_exception : cellWith span7 2 (span7.skip.erase 39802) = false := by decide +kernel
theorem step_needs_right_exception : cellWith span7 2 (39803 :: span7.skip.erase 39802) = false := by decide +kernel
theorem free_accepts : cellWith span4 2 span4.skip = true := by decide +kernel
theorem free_needs_exception : cellWith span4 2 (span4.skip.erase 472655) = false := by decide +kernel
theorem free_needs_right_exception : cellWith span4 2 (472656 :: span4.skip.erase 472655) = false := by decide +kernel

/-- Five inputs around an exception of a patch. -/
noncomputable def aroundWith (skip : List Nat) : Bool :=
  Quot.Patch.swept { patch17 with lo := patch17.lo+4797168, hi := patch17.lo+4797173, skip := skip } tanhKind

theorem patch_accepts : aroundWith [2] = true := by decide +kernel
theorem patch_needs_exception : aroundWith [] = false := by decide +kernel
theorem patch_needs_right_exception : aroundWith [1] = false := by decide +kernel

/-! The quotient of a cell or of a patch. -/

/-- The accuracy of a quotient with `n` coefficients, held against the precision `p`. -/
noncomputable def accurate (x : Piece) (n p : Nat) : Bool := x.test (fun _ => true) n p 1 0

/-- The quotients have as many coefficients as they need. -/
theorem quotient_needs_terms : (accurate (Quot.Span.piece span7 tanhKind span7.c0) span7.n span7.p &&
    !accurate (Quot.Span.piece { span7 with n := 3 } tanhKind span7.c0) 3 span7.p &&
    accurate (Quot.Patch.piece patch17 tanhKind) patch17.n patch17.p &&
    !accurate (Quot.Patch.piece { patch17 with n := 15 } tanhKind) 15 patch17.p) = true := by decide +kernel

/-! The facts about the ranges. -/

/-- A span must cover its inputs: neither the first nor the last cell may be missing. -/
theorem span_needs_every_cell : (span7.sound tanhKind &&
    !Quot.Span.sound { span7 with c0 := span7.c0+1, count := span7.count-1 } tanhKind &&
    !Quot.Span.sound { span7 with count := span7.count-1 } tanhKind) = true := by decide +kernel

/-- The binade of the values must be the right one, at both ends. -/
theorem binade_is_checked : (span7.ok tanhKind && !Quot.Span.ok { span7 with K := span7.K+1 } tanhKind &&
    !Quot.Span.ok { span7 with K := span7.K-1 } tanhKind && patch17.ok tanhKind &&
    !Quot.Patch.ok { patch17 with K := patch17.K+1 } tanhKind && !Quot.Patch.ok { patch17 with K := patch17.K-1 } tanhKind) = true := by
  decide +kernel

/-- No range may be missing. -/
theorem every_range_is_needed :
    (covers ((spans.filter fun r => r.g == 25).map fun r => (r.lo, r.hi)) (2^23) (last 25) &&
    !covers (((spans.filter fun r => r.g == 25).eraseIdx 1).map fun r => (r.lo, r.hi)) (2^23) (last 25)) = true := by
  decide +kernel

/-- A smaller separation than the error bound needs does not fit, nor does a coarser quotient. -/
theorem separation_is_checked : (spanFits span7 && !spanFits { span7 with r1 := span7.r1-1 } &&
    !spanFits { span7 with p := span7.p-1 } && patchFits patch17 && !patchFits { patch17 with r1 := patch17.r1-1 }) = true := by
  decide +kernel

/-! The point checks notice one unit in the last place and every lost part. -/

noncomputable def point (g : Nat) (s : Int) (f : W → W) : Bool :=
  Quot.pointOk tanhKind hardWords (fun x ok => ok (f x)) g s

/-- The result from `1/8` on without the low word of the exponential. -/
def lossy (a : W) : W :=
  let n := core (fmul 0x40000000#32 a)
  fadd (ratio ⟨n.1.hi, 0#32⟩ n.2).hi (ratio ⟨n.1.hi, 0#32⟩ n.2).lo

/-- The result from `1/8` on without the low word of the denominator. -/
def coarse (a : W) : W :=
  let w := Sech.shifted (core (fmul 0x40000000#32 a)).1 (core (fmul 0x40000000#32 a)).2
  let r := asif_df_div (asif_df_add_f w (fneg 0x3f800000#32)) ⟨(asif_df_add_f w 0x3f800000#32).hi, 0#32⟩
  fadd r.hi r.lo

/-- The result below `1/8` without the low word of `tanh a - a`. -/
def blunt (a : W) : W :=
  let r := asif_df_add ⟨a, 0#32⟩ ⟨(delta a).hi, 0#32⟩
  fadd r.hi r.lo

theorem middle_accepts : point 23 (span4.lo + 164399) middle = true := by decide +kernel
theorem middle_needs_low_word : point 23 (span4.lo + 164399) lossy = false := by decide +kernel
theorem middle_needs_denominator : point 23 (span4.lo + 164399) coarse = false := by decide +kernel
theorem near_accepts : point 27 (patch17.lo + 4797170) near = true := by decide +kernel
theorem near_needs_low_word : point 27 (patch17.lo + 4797170) blunt = false := by decide +kernel
theorem point_rejects : (point 27 (patch17.lo + 4797170) (fun x => near x + 1#32) ||
    point 27 (patch17.lo + 4797170) (fun x => near x - 1#32) || point 23 (span4.lo + 164399) (fun x => middle x + 1#32) ||
    point 23 (span4.lo + 164399) (fun x => middle x - 1#32)) = false := by decide +kernel

/-! The table of hard cases. -/

/-- The arithmetic alone is wrong on every entry of the table. -/
theorem hard_inputs_are_wrong : (hardWords.all fun x => !hardOk x (outcome x)) = true := by decide +kernel

/-- An entry may not be one unit off. -/
theorem hard_rejects : (ASIF_HARD_TANH.all fun l => let x := at1 l 0#32 &&& 0x7fffffff#32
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
  check (2^90) p (start 154 130) (closeNeg (2^90) (gap*2^106) (2^160*34/100) 75 78 79 coeffs true)

theorem error_accepts : bound program 150 = true := by decide +kernel
theorem error_needs_low_part : bound (program.map lostLow) 150 = false := by decide +kernel
theorem error_needs_coefficient : bound (program.map wrongCoefficient) 150 = false := by decide +kernel
theorem error_bound_is_tight : bound program 128 = false := by decide +kernel

/-! The ends are sharp. -/

theorem ends_are_sharp : as_if_tanhf_cr 0x41102cb3#32 = 0x3f7fffff#32 ∧
    as_if_tanhf_cr 0x41102cb4#32 = 0x3f800000#32 := by decide +kernel

/-- One is not the nearest number to the value at the last input before the constant result. -/
theorem limit_is_sharp : (tanhKind.right 20 (last 20 - 1) 0x3f7fffff && !tanhKind.right 20 (last 20 - 1) 0x3f800000) = true := by
  decide +kernel

end AsIf.Tanhf
