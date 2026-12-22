import AsIf.MathCore.Rsqrt1pPoints

/-!
The checks behind `1/sqrt(1+x)` reject wrong facts. Each case is one of the real computations with
one thing changed, next to the unchanged one.
-/

namespace AsIf.Rsqrt1p
open Packed Alg MathCore EFT EFT.Lane
open Sweep (forceMoments)

set_option Elab.async false
set_option maxRecDepth 8000

/-- The first run of a binade, cut to `n` blocks. -/
def short (runs : List CurveRun) (b n : Nat) : CurveRun :=
  { (runs.filter fun u => Nat.beq u.b b).headD ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, []⟩ with n := n }
noncomputable def clears (q : Curve) (u : CurveRun) : Bool :=
  forceMoments (moments (33+6*u.k) u.k) fun s => u.clear q s

/-! The sweeps need each exception, the right curve and a true error bound. -/

theorem sweep_accepts : clears (curvePos 124) (short runsPos 124 24) = true ∧
    clears (curveNeg 123) (short runsNeg 123 5) = true := by decide +kernel
theorem sweep_needs_exceptions :
    clears (curvePos 124) { short runsPos 124 24 with skip := [] } = false ∧
    clears (curveNeg 123) { short runsNeg 123 5 with skip := [] } = false := by decide +kernel
theorem sweep_needs_curve : clears (curveNeg 124) (short runsPos 124 1) = false ∧
    clears (curvePos 123) (short runsNeg 123 1) = false := by decide +kernel
theorem sweep_needs_error : clears (curvePos 124) { short runsPos 124 1 with R := 1 } = false ∧
    clears (curveNeg 123) { short runsNeg 123 1 with R := 1 } = false := by decide +kernel
/-- A part that names no run says nothing, so every run has to be named. -/
theorem parts_need_all : (short runsPos 124 1 :: runsPos).all (fun u =>
    [(124, 15, 2^23+1)].any fun p => Nat.beq u.b p.1 && Nat.beq u.k p.2.1 && Nat.beq u.a p.2.2) =
    false := by decide +kernel

/-! The margin, the binade of the result and the cover are checked too. -/

theorem ok_accepts : (short runsPos 124 128).ok (curvePos 124) 108 = true ∧
    (short runsNeg 123 128).ok (curveNeg 123) 108 = true := by decide +kernel
theorem ok_needs_margin : (short runsPos 124 128).ok (curvePos 124) 109 = false ∧
    (short runsNeg 123 128).ok (curveNeg 123) 109 = false := by decide +kernel
theorem ok_needs_unit : { short runsPos 124 128 with h := 64 }.ok (curvePos 124) 108 = false ∧
    { short runsNeg 123 128 with h := 65 }.ok (curveNeg 123) 108 = false := by decide +kernel
theorem cover_needs_all :
    allCovered (runsPos.filter fun u => !(Nat.beq u.b 124 && Nat.beq u.j 0)) 102 82 = false ∧
    allCovered (runsNeg.filter fun u => !(Nat.beq u.b 123 && Nat.beq u.j 0)) 102 25 = false ∧
    allCovered (runsTail.filter fun u => !(Nat.beq u.b 184 && Nat.beq u.j 0)) 184 2 = false := by
  decide +kernel

/-! The gap around a scaled result: the odd number below it, and no result that is an odd number. -/

theorem gap_accepts : gapOk (curvePos 184) 93 9039928 22855849 = true := by decide +kernel
theorem gap_rejects : gapOk (curvePos 184) 93 9039928 22855847 = false ∧
    gapOk (curvePos 184) 93 9039928 22855851 = false ∧
    gapOk (curvePos 184) 93 9039928 22855848 = false ∧
    gapOk (curvePos 184) 93 9039929 22855849 = false := by decide +kernel
theorem gap_needs_distance : gapOk ⟨true, false, 0, 1, 0, 0, 9⟩ 40 0 3 = false ∧
    gapOk ⟨true, false, 0, 1, 0, 0, 9⟩ 40 0 1 = false ∧
    gapOk ⟨true, false, 0, 1, 0, 0, 16⟩ 40 0 3 = true := by decide +kernel

/-! The direct evaluation finds the inputs on which the arithmetic alone is wrong. -/

noncomputable def plain (x : W) : W :=
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x38000000#32) (smallF x) (mainF x)
noncomputable def at' (f : W → W) (x : W) : Bool :=
  pointOk (if 2^31 ≤ x.toNat then curveNeg else curvePos) f (decide (2^31 ≤ x.toNat)) false
    (x.toNat % 2^31 / 2^23) (2^23 + x.toNat % 2^23)

theorem table_is_needed : hardWords.all (fun x => !at' plain x) = true := by decide +kernel
theorem point_accepts : at' plain 0x3f800001#32 = true ∧ at' plain 0xbf000001#32 = true ∧
    at' plain 0x34000001#32 = true := by decide +kernel
theorem point_rejects : at' (fun x => plain x + 1#32) 0x3f800001#32 = false ∧
    at' (fun x => plain x - 1#32) 0xbf000001#32 = false ∧
    at' (fun x => fneg (plain x)) 0xbf000001#32 = false := by decide +kernel

end AsIf.Rsqrt1p
