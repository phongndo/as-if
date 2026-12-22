import AsIf.MathCore.Sqrt1pm1Points

/-!
The checks behind `sqrt(1+x)-1` reject wrong facts. Each case is one of the real computations with
one thing changed, next to the unchanged one.
-/

namespace AsIf.Sqrt1pm1
open Packed Alg MathCore EFT EFT.Lane
open Sweep (forceMoments)

set_option Elab.async false
set_option maxRecDepth 8000

/-- The widest run of a binade, cut to `n` blocks. -/
def short (runs : List CurveRun) (b n : Nat) : CurveRun :=
  { (runs.filter fun u => Nat.beq u.b b && Nat.beq u.k 15).headD
      ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, []⟩ with n := n }
noncomputable def clears (q : Curve) (u : CurveRun) : Bool :=
  forceMoments (moments (33+6*u.k) u.k) fun s => u.clear q s

/-! The sweeps need each exception, the right curve and a true error bound. -/

theorem sweep_accepts : clears (curvePos 123) (short runsPos 123 1) = true ∧
    clears (curveNeg 122) (short runsNeg 122 5) = true := by decide +kernel
theorem sweep_needs_exceptions :
    clears (curvePos 123) { short runsPos 123 1 with skip := [] } = false ∧
    clears (curveNeg 122) { short runsNeg 122 5 with skip := [] } = false := by decide +kernel
theorem sweep_needs_curve : clears (curveNeg 123) (short runsPos 123 1) = false ∧
    clears (curvePos 122) (short runsNeg 122 5) = false := by decide +kernel
theorem sweep_needs_error : clears (curvePos 123) { short runsPos 123 1 with R := 1 } = false ∧
    clears (curveNeg 122) { short runsNeg 122 1 with R := 1 } = false := by decide +kernel

/-! The margin, the binade of the result and the cover are checked too. -/

theorem ok_accepts : (short runsPos 123 5).ok (curvePos 123) 125 = true ∧
    (short runsNeg 122 249).ok (curveNeg 122) 125 = true := by decide +kernel
theorem ok_needs_margin : (short runsPos 123 5).ok (curvePos 123) 126 = false ∧
    (short runsNeg 122 249).ok (curveNeg 122) 126 = false := by decide +kernel
theorem ok_needs_unit : { short runsPos 123 5 with h := 69 }.ok (curvePos 123) 125 = false ∧
    { short runsNeg 122 249 with h := 69 }.ok (curveNeg 122) 125 = false := by decide +kernel
theorem cover_needs_all :
    allCovered (runsPos.filter fun u => !(Nat.beq u.b 123 && Nat.beq u.h 69)) 102 153 = false ∧
    allCovered (runsNeg.filter fun u => !(Nat.beq u.b 122 && Nat.beq u.h 69)) 102 25 = false := by
  decide +kernel

/-! The direct evaluation finds the inputs on which the arithmetic alone is wrong. -/

noncomputable def plain (x : W) : W :=
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x38000000#32) (smallF x) <|
  cond ((!(x &&& 0x80000000#32 != 0)) && fle 0x41800000#32 x) (largeF x) (middleF x)
noncomputable def at' (f : W → W) (x : W) : Bool :=
  pointOk (if 2^31 ≤ x.toNat then curveNeg else curvePos) f (decide (2^31 ≤ x.toNat))
    (decide (2^31 ≤ x.toNat)) (x.toNat % 2^31 / 2^23) (2^23 + x.toNat % 2^23)

/-- The entries on which the arithmetic alone is right. -/
def spare : List W := []

theorem table_is_needed : hardWords.all (fun x => !at' plain x || spare.contains x) = true := by
  decide +kernel
theorem point_accepts : at' plain 0x3f800001#32 = true ∧ at' plain 0xbf000001#32 = true ∧
    at' plain 0x34000001#32 = true := by decide +kernel
theorem point_rejects : at' (fun x => plain x + 1#32) 0x3f800001#32 = false ∧
    at' (fun x => plain x - 1#32) 0xbf000001#32 = false ∧
    at' (fun x => fneg (plain x)) 0xbf000001#32 = false := by decide +kernel

end AsIf.Sqrt1pm1
