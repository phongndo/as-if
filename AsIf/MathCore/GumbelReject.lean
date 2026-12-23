import AsIf.MathCore.GumbelAll

/-!
The checks behind `gumbel_cdff` reject wrong facts. Each case is one of the real computations with one
thing changed, next to the unchanged one.
-/

namespace AsIf.Gumbel
open Alg Packed Sweep MathCore EFT.Lane

set_option maxRecDepth 100000
set_option Elab.async false

/-- Two blocks for inputs just below -1, with the listed input 8389117. -/
def first : Run := ⟨true, 127, 28, 11, 2, 8388608, 2, 8388608, 8392704, 4976377506091, 454013814541, [8389117]⟩

theorem first_accepted : clearOk first = true ∧ first.ok = true := by decide +kernel
/-- The listed input is really close to a midpoint. -/
theorem needs_listed : clearOk { first with skip := [] } = false := by decide +kernel
/-- A thousand times the distance is not true. -/
theorem needs_distance : clearOk { first with D := 1000*first.D } = false := by decide +kernel
/-- The cubic for positive inputs does not serve for negative ones. -/
theorem needs_side : ({ first with neg := false } : Run).ok = false := by decide +kernel
/-- The spacing belongs to the binade of the results. -/
theorem sizes_need_spacing : ({ first with h := 27 } : Run).ok = false ∧ ({ first with h := 29 } : Run).ok = false := by
  decide +kernel
theorem sizes_need_rest : ({ first with R := first.R/2 } : Run).ok = false := by decide +kernel
theorem sizes_need_margin : ({ first with D := first.R } : Run).ok = false := by decide +kernel
theorem sizes_need_blocks : ({ first with n := 1 } : Run).ok = false := by decide +kernel
/-- The rate `e = 2.718...` is not below 2. -/
theorem sizes_need_rate : ({ first with e := 1 } : Run).ok = false := by decide +kernel

/-- An exponent field without its first run is not covered. -/
theorem cover_needs_runs : ([true, false].all fun s => (List.range' 99 (cond s 31 33)).all fun b =>
    !chain (last s b) ((runs.filter fun u => (u.neg == s) && Nat.beq u.b b).drop 1) (2^23)) = true := by decide +kernel

/-- Without the table some results are wrong, on both sides of 0: the arithmetic runs, and its result is not between the
midpoints. -/
theorem table_needed : nextK (val 0x3ff25413#32 + (Lam.B:Int)).toNat (fun y => !insideF y (rateAt 0x3ff25413)) = true ∧
    nextK (val 0xc08f3a09#32 + (Lam.B:Int)).toNat (fun y => !insideF y (rateAt 0xc08f3a09)) = true := by decide +kernel

/-- The input `-1.0000607`, listed above, is close to a midpoint, but the arithmetic is right. -/
theorem needs_run : runOk (codeOf true 127 8389117) = true := by decide +kernel

/-- A neighbour of the result, and the result for the other sign, are rejected. -/
theorem inside_rejects : insideF 0x3f5c360f (rateAt 0x3ff25413) = true ∧ insideF 0x3f5c360e (rateAt 0x3ff25413) = false ∧
    insideF 0x3f5c3610 (rateAt 0x3ff25413) = false ∧ insideF 0x3f5c360f (rateAt 0xbff25413) = false := by decide +kernel

/-- The results become 0 about 256 inputs before `edge`, not earlier. -/
theorem edge_rejects : insideF 0 (rate true 129 edge) = true ∧ insideF 1 (rate true 129 edge) = false ∧
    insideF 0 (rate true 129 (edge - 2^8 - 1)) = false := by decide +kernel

end AsIf.Gumbel
