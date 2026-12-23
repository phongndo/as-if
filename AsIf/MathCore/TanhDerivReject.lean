import AsIf.MathCore.TanhDerivBranch

/-!
The checks behind `tanh_derivf` reject wrong facts. Each case is one of the real computations with
one thing changed, next to the unchanged one. `SigmoidDerivReject` has the cases for the range that comes from there.
-/

namespace AsIf.TanhDeriv
open MathCore Real32 EFT EFT.Lane Grid Hyp AsIf.Quot
open AsIf.SigmoidDeriv (power)
open AsIf.Exp (wordOf)

set_option maxRecDepth 100000
set_option Elab.async false

/-! The sweep needs each exception, and the right one. -/

noncomputable def cellWith (r : Quot.Span) (i : Nat) (skip : List Nat) : Bool := Quot.Span.part { r with skip := skip } (slope 2) i 1

theorem step_accepts : cellWith span4 25 span4.skip = true := by decide +kernel
theorem step_needs_exception : cellWith span4 25 (span4.skip.erase 73129) = false := by decide +kernel
theorem step_needs_right_exception : cellWith span4 25 (73130 :: span4.skip.erase 73129) = false := by decide +kernel


/-! The facts about the ranges. -/

/-- A span must cover its inputs: neither the first nor the last cell may be missing. -/
theorem span_needs_every_cell : (span4.sound (slope 2) &&
    !Quot.Span.sound { span4 with c0 := span4.c0+1, count := span4.count-1 } (slope 2) &&
    !Quot.Span.sound { span4 with count := span4.count-1 } (slope 2)) = true := by decide +kernel

/-- The binade of the values must be the right one, at both ends. -/
theorem binade_is_checked : (span4.ok (slope 2) && !Quot.Span.ok { span4 with K := span4.K+1 } (slope 2) &&
    !Quot.Span.ok { span4 with K := span4.K-1 } (slope 2)) = true := by decide +kernel

/-- No range may be missing. -/
theorem every_range_is_needed : (!covers ((spans.eraseIdx 1).map fun r => (r.lo, r.hi)) start limit &&
    !covers (spans.map fun r => (r.lo, r.hi)) (start - 1) limit) = true := by decide +kernel

/-- A smaller separation than the error bound needs does not fit. -/
theorem separation_is_checked : (spanFits span4 && !spanFits { span4 with r1 := span4.r1-1 }) = true := by decide +kernel

/-- `sigmoid'` is no longer normal at the end of its range, 88.3. -/
theorem normal_range_ends : positive ⟨1, 0, 0⟩ ((slope 0).mix 17 11573658 17 130) 17 11573658 = false := by decide +kernel

/-! The point checks notice one unit in the last place and a lost low word. -/

noncomputable def point (g : Nat) (s : Int) (f : W → W) : Bool := Quot.pointOk (slope 2) [] (fun x ok => ok (f x)) g s

/-- The result without the low word of the core. -/
def cut (b : W) : W := asif_mc_scale_df_pow2 ⟨(core (fneg b)).1.hi, 0#32⟩ ((core (fneg b)).2 + 2#32)

theorem tail_accepts : point 17 (span4.lo + 73129) (power 2#32) = true := by decide +kernel
theorem tail_needs_low_word : point 17 (span4.lo + 73129) cut = false := by decide +kernel
theorem point_rejects : (point 17 (span4.lo + 73129) (fun x => power 2#32 x + 1#32) ||
    point 17 (span4.lo + 73129) (fun x => power 2#32 x - 1#32)) = false := by decide +kernel
/-- The power of 2 matters. -/
theorem tail_needs_power : point 17 (span4.lo + 73129) (power 1#32) = false := by decide +kernel

/-! The table of hard cases. -/

/-- The arithmetic alone is wrong on every entry of the table. -/
theorem hard_inputs_are_wrong : (hardMags.all fun x => !hardOk x (outcome x)) = true := by decide +kernel

/-- An entry may not be one unit off. -/
theorem hard_rejects : (ASIF_HARD_TANH_DERIV.all fun l => let x := at1 l 0#32 &&& 0x7fffffff#32
    hardOk x (at1 l 1#32) && !hardOk x (at1 l 1#32 + 1#32) && !hardOk x (at1 l 1#32 - 1#32)) = true := by decide +kernel

/-! The ends are sharp. -/

theorem limit_is_sharp : positive ⟨1, 0, 0⟩ (neg ((slope 2).mix 17 (limit - 1) (2^20 - 1) 170)) 17 (limit - 1) = false := by
  decide +kernel

theorem ends_are_sharp : as_if_tanh_derivf_cr 0x393504f3#32 = 0x3f800000#32 ∧
    as_if_tanh_derivf_cr 0x393504f4#32 = 0x3f7fffff#32 ∧
    as_if_tanh_derivf_cr 0x4252b77c#32 = 0x00000001#32 ∧
    as_if_tanh_derivf_cr 0x4252b77d#32 = 0x00000000#32 := by decide +kernel

end AsIf.TanhDeriv
