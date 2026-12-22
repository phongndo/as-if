import AsIf.MathCore.LorentzPoints

/-!
The checks behind `1/sqrt(1-x^2)` reject wrong facts. Each case is one of the real computations with
one thing changed, next to the unchanged one.
-/

namespace AsIf.Lorentz
open Packed Alg MathCore EFT EFT.Lane
open Sweep (forceMoments)

set_option Elab.async false
set_option maxRecDepth 8000

/-- The first run of a binade, cut to `n` blocks. -/
def short (b n : Nat) : CurveRun :=
  { (runs.filter fun u => Nat.beq u.b b).headD ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, []⟩ with n := n }
noncomputable def clears (q : Curve) (u : CurveRun) : Bool :=
  forceMoments (moments (33+6*u.k) u.k) fun s => u.clear q s

/-! The sweep needs each exception, the right curve and a true error bound. -/

theorem sweep_accepts : clears (curve 122) (short 122 11) = true := by decide +kernel
theorem sweep_needs_exceptions : clears (curve 122) { short 122 11 with skip := [] } = false := by
  decide +kernel
theorem sweep_needs_curve : clears { curve 122 with c2 := 1 } (short 122 1) = false ∧
    clears (curve 123) (short 122 1) = false := by decide +kernel
theorem sweep_needs_error : clears (curve 122) { short 122 1 with R := 1 } = false := by
  decide +kernel

/-! The margin, the binade of the result and the cover are checked too. -/

theorem ok_accepts : (short 122 128).ok (curve 122) 138 = true := by decide +kernel
theorem ok_needs_margin : (short 122 128).ok (curve 122) 139 = false := by decide +kernel
theorem ok_needs_unit : { short 122 128 with h := 65 }.ok (curve 122) 138 = false := by decide +kernel
theorem cover_needs_all : allCovered (runs.filter fun u => !(Nat.beq u.b 122 && Nat.beq u.j 0))
    114 13 = false := by decide +kernel

/-! The direct evaluation finds the inputs on which the arithmetic alone is wrong. -/

noncomputable def at' (f : W → W) (x : W) : Bool :=
  pointOk curve f (decide (2^31 ≤ x.toNat)) false (x.toNat % 2^31 / 2^23) (2^23 + x.toNat % 2^23)

theorem table_is_needed : hardWords.all (fun x => !at' mainF x) = true := by decide +kernel
theorem point_accepts : at' mainF 0x3f000001#32 = true ∧ at' mainF 0xbf000001#32 = true := by
  decide +kernel
theorem point_rejects : at' (fun x => mainF x + 1#32) 0x3f000001#32 = false ∧
    at' (fun x => mainF x - 1#32) 0xbf000001#32 = false ∧
    at' (fun x => fneg (mainF x)) 0xbf000001#32 = false := by decide +kernel

end AsIf.Lorentz
