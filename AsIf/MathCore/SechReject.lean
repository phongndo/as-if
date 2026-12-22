import AsIf.MathCore.SechBranch
import AsIf.MathCore.SechNear

/-!
The checks behind `sechf` reject wrong facts. Each case is one of the real computations with
one thing changed, next to the unchanged one.
-/

namespace AsIf.Sech
open MathCore Real32 EFT EFT.Lane Hyp
open AsIf.Exp (wordOf LN)

set_option maxRecDepth 100000
set_option Elab.async false

/-! Both sweep engines need each exception, and the right one. -/

noncomputable def cellWith (r : Span) (i : Nat) (skip : List Nat) : Bool :=
  Span.part { r with skip := skip } i 1

theorem step_accepts : cellWith span12 3 span12.skip = true := by decide +kernel
theorem step_needs_exception : cellWith span12 3 (span12.skip.erase 1187083) = false := by decide +kernel
theorem step_needs_right_exception : cellWith span12 3 (1187084 :: span12.skip.erase 1187083) = false := by decide +kernel
theorem free_accepts : cellWith span40 633 span40.skip = true := by decide +kernel
theorem free_needs_exception : cellWith span40 633 (span40.skip.erase 3597492) = false := by decide +kernel
theorem free_needs_right_exception : cellWith span40 633 (3597493 :: span40.skip.erase 3597492) = false := by
  decide +kernel

/-! The quotient of a cell. -/

/-- The first quotient of `span12` with `n` coefficients, held against the bound for `m` of them. -/
def closeWith (n m : Nat) (d : List Int) : Bool :=
  Nat.ble ((divide (d.headD 0) d.tail LN n [((2^(548 + 80*n) : Nat) : Int)]).2*2^(41 + m)) (2^(548 + 80*n))

/-- Eight coefficients are accurate enough, and six are not. -/
theorem quotient_needs_terms : (closeWith 8 8 (den (rho span12.c0)) && !closeWith 6 8 (den (rho span12.c0))) = true := by
  decide +kernel

/-! The facts about the ranges. -/

/-- A span must cover its inputs: neither the first nor the last cell may be missing. -/
theorem span_needs_every_cell : (span12.sound &&
    !Span.sound { span12 with c0 := span12.c0+1, count := span12.count-1 } &&
    !Span.sound { span12 with count := span12.count-1 }) = true := by decide +kernel

/-- The binade of the values must be the right one, at both ends. -/
theorem binade_is_checked : (span22.ok && !Span.ok { span22 with K := span22.K+1 } &&
    !Span.ok { span22 with K := span22.K-1 } && !Span.ok { span22 with hi := span22.hi+1000 }) = true := by
  decide +kernel

/-- No range may be missing. -/
theorem every_range_is_needed :
    (covers ((spans.filter fun r => r.g == 20).map fun r => (r.lo, r.hi)) (2^23) (last 20) &&
    !covers (((spans.filter fun r => r.g == 20).eraseIdx 1).map fun r => (r.lo, r.hi)) (2^23) (last 20)) = true := by
  decide +kernel

/-- A smaller separation than the error bound needs does not fit. -/
theorem separation_is_checked : (spanFits span12 && !spanFits { span12 with r1 := span12.r1-1 }) = true := by
  decide +kernel

/-! The point checks notice one unit in the last place, a lost low word and a missing denominator. -/

noncomputable def point (r : Span) (i : Nat) (f : W → W) : Bool :=
  pointOk hardWords (fun x ok => ok (f x)) r.g (r.lo + i)

/-- The result without the low word of the denominator. -/
def lossy (a : W) : W :=
  let r := core (fneg a)
  asif_mc_scale_df_pow2 (asif_df_div r.1 ⟨(under r.1 r.2).hi, 0#32⟩) (r.2 + 1#32)

theorem middle_accepts : (point span12 100728 middle && point span22 246815 middle) = true := by decide +kernel
theorem middle_needs_low_word : (point span12 100728 lossy || point span22 246815 lossy) = false := by decide +kernel
/-- Below 20 the denominator matters. -/
theorem middle_needs_denominator : (point span12 100728 tail || point span22 246815 tail) = false := by decide +kernel

/-- The result from 20 on without the low word of the core. That word matters where the result is subnormal. -/
def cut (a : W) : W := asif_mc_scale_df_pow2 ⟨(core (fneg a)).1.hi, 0#32⟩ ((core (fneg a)).2 + 1#32)

theorem tail_accepts : point span41 3172524 tail = true := by decide +kernel
theorem tail_needs_low_word : point span41 3172524 cut = false := by decide +kernel
theorem point_rejects : (point span22 246815 (fun x => middle x + 1#32) ||
    point span22 246815 (fun x => middle x - 1#32)) = false := by decide +kernel

/-! The table of hard cases. -/

/-- The arithmetic alone is wrong on every entry of the table. -/
theorem hard_inputs_are_wrong : (hardMags.all fun x => !hardOk x (outcome x)) = true := by decide +kernel

/-- An entry may not be one unit off. -/
theorem hard_rejects : (ASIF_HARD_SECH.all fun l => hardOk (at1 l 0#32 &&& 0x7fffffff#32) (at1 l 1#32) &&
    !hardOk (at1 l 0#32 &&& 0x7fffffff#32) (at1 l 1#32 + 1#32) &&
    !hardOk (at1 l 0#32 &&& 0x7fffffff#32) (at1 l 1#32 - 1#32)) = true := by decide +kernel

/-! The result is 1 up to `2^-12`, and 0 from `151*ln 2` on. -/

theorem ends_are_sharp : as_if_sechf_cr 0x39800000#32 = 0x3f800000#32 ∧ as_if_sechf_cr 0x39800001#32 = 0x3f7fffff#32 ∧
    as_if_sechf_cr 0xb9800001#32 = 0x3f7fffff#32 ∧ as_if_sechf_cr 0x42d15498#32 = 1#32 ∧
    as_if_sechf_cr 0x42d15499#32 = 0#32 := by decide +kernel

end AsIf.Sech
