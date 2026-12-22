import AsIf.MathCore.Hypot1Points

/-!
The checks behind `sqrt(1+x^2)` reject wrong facts. Each case is one of the real computations with
one thing changed, next to the unchanged one. The other square-root curves use the same checks.
-/

namespace AsIf.Hypot1
open Packed Alg MathCore EFT EFT.Lane
open Sweep (forceMoments)

set_option Elab.async false
set_option maxRecDepth 4000

/-- The first run of a binade, cut to `n` blocks. -/
def short (b n : Nat) : CurveRun :=
  { (runs.filter fun u => Nat.beq u.b b).headD ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, []⟩ with n := n }
noncomputable def clears (q : Curve) (u : CurveRun) : Bool :=
  forceMoments (moments (33+6*u.k) u.k) fun s => u.clear q s

/-! The sweep needs each exception, a cubic of the right curve and a true error bound. -/

theorem sweep_accepts : clears (curve 128) (short 128 160) = true := by decide +kernel
theorem sweep_needs_exceptions : clears (curve 128) { short 128 160 with skip := [] } = false := by
  decide +kernel
theorem sweep_needs_curve :
    clears { curve 128 with c0 := (curve 128).c0 + 2^23 } (short 128 1) = false := by decide +kernel
theorem sweep_needs_root : clears (curve 128) { short 128 1 with g := 2^90 } = false := by
  decide +kernel
theorem sweep_needs_error : clears (curve 128) { short 128 1 with R := 1 } = false := by
  decide +kernel

/-! The margin, the binade of the result and the cover are checked too. -/

theorem ok_accepts : (short 128 1918).ok (curve 128) 85 = true := by decide +kernel
theorem ok_needs_margin : (short 128 1918).ok (curve 128) 86 = false := by decide +kernel
theorem ok_needs_unit : { short 128 1918 with h := 62 }.ok (curve 128) 85 = false := by
  decide +kernel
theorem ok_needs_end : { short 128 1918 with z := 2^24 }.ok (curve 128) 85 = false := by
  decide +kernel
theorem ok_needs_low : { short 128 1918 with low := 2*(short 128 1918).low }.ok (curve 128) 85 =
    false := by decide +kernel
theorem cover_needs_all : allCovered (runs.filter fun u => !(Nat.beq u.b 128 && Nat.beq u.h 62))
    114 25 = false := by decide +kernel

/-! The direct evaluation finds the inputs on which the arithmetic alone is wrong. -/

noncomputable def plain (x : W) : W :=
  forceWord (x &&& 0x7fffffff#32) fun a => twoProdF a a fun p => dfAddWordF p 0x3f800000#32 fun z =>
    dfSqrtF z fun r => addF r.hi r.lo fun w => w
noncomputable def at' (f : W → W) (x : W) : Bool :=
  pointOk curve f (decide (2^31 ≤ x.toNat)) false (x.toNat % 2^31 / 2^23) (2^23 + x.toNat % 2^23)

theorem table_accepts : hardWords.all (at' as_if_hypot1f_cr) = true := by decide +kernel
theorem table_is_needed : hardWords.all (fun x => !at' plain x) = true := by decide +kernel
theorem point_accepts : at' plain 0x3f800001#32 = true := by decide +kernel
theorem point_rejects : at' (fun x => fadd (plain x) 0x34000000#32) 0x3f800001#32 = false ∧
    at' (fun x => fneg (plain x)) 0x3f800001#32 = false := by decide +kernel

/-- `sqrt(1+x^2)` is a midpoint for this input, and the tie goes to the even word. -/
theorem tie_needs_even : at' (fun _ => 0x45000000#32) 0x44ffffff#32 = true ∧
    at' (fun _ => 0x45000001#32) 0x44ffffff#32 = false ∧
    at' (fun _ => 0x44ffffff#32) 0x44ffffff#32 = false := by decide +kernel

end AsIf.Hypot1
