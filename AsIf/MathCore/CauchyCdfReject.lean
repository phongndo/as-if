import AsIf.MathCore.CauchyCdfAll

/-!
The checks behind `cauchy_cdff` reject wrong facts. Each case is one of the real computations with one
thing changed, next to the unchanged one.
-/

namespace AsIf.CauchyCdf
open Alg Packed Sweep MathCore
open Atan (Run)
open AtOver (inside codeOf)

set_option Elab.async false

/-- Two blocks of the binade 127, with the listed input 8752228. -/
def first : Run := ⟨127, 25, 12, 8749056, 2, 8749056, 8757248, 13000816066706, 699979386757, [8752228]⟩

theorem first_accepted : clears [first] = true ∧ sizes first = true := by decide +kernel
/-- The listed input is really close to a midpoint. -/
theorem needs_listed : clears [{ first with skip := [] }] = false := by decide +kernel
/-- A hundred times the distance is not true. -/
theorem needs_distance : clears [{ first with D := 100*first.D }] = false := by decide +kernel
theorem sizes_need_rest : sizes { first with E := 0 } = false := by decide +kernel
theorem sizes_need_margin : sizes { first with D := first.E } = false := by decide +kernel
theorem sizes_need_blocks : sizes { first with n := 1 } = false := by decide +kernel

/-- One block of the quotient, with the listed significand 11546519. -/
def firstFlat : Flat := ⟨25, 11, 11546419, 1, 11546419, 11548467, 1959681040166, 16194, [11546519]⟩

theorem flat_accepted : flatsClear [firstFlat] = true ∧ firstFlat.ok = true := by decide +kernel
theorem flat_needs_listed : flatsClear [{ firstFlat with skip := [] }] = false := by decide +kernel
/-- A thousand times the distance is not true. -/
theorem flat_needs_distance : flatsClear [{ firstFlat with D := 1000*firstFlat.D }] = false := by decide +kernel
/-- The bound of the last coefficient is checked in every block. -/
theorem flat_needs_last : flatsClear [{ firstFlat with F := 0 }] = false := by decide +kernel
/-- The spacing belongs to the binade of the results. -/
theorem flat_binade : firstFlat.above = true ∧ firstFlat.below = true ∧ ({ firstFlat with h := 24 } : Flat).above = false ∧
    ({ firstFlat with h := 26 } : Flat).below = false := by decide +kernel

/-- An exponent field without its first run is not covered. -/
theorem cover_needs_runs : chain (flats.map fun u => (u.lo, u.hi)) (2^23) = true ∧
    chain ((flats.drop 1).map fun u => (u.lo, u.hi)) (2^23) = false ∧
    chain ((last254.drop 1).map fun u => (u.lo, u.hi)) (2^23) = false := by decide +kernel

/-- The rounded sum is wrong for every input of the table below `2^28`. -/
theorem table_needed : ((table.filter fun p => Nat.blt (p.1 % 2^31) (155*2^23)).all fun p => !runOk p.1) = true := by
  decide +kernel

/-- For the input 8752228 of the binade 127 the distance alone is not enough. The arithmetic is. -/
theorem needs_run : pointFar false 127 25 8752228 = false ∧ runOk (codeOf 127 8752228) = true := by decide +kernel

/-- A neighbour of the result is rejected. -/
theorem inside_rejects : inside 0x3f20a7f5 (exactAt 0x3ed8ec51) 0 = true ∧
    inside 0x3f20a7f4 (exactAt 0x3ed8ec51) 0 = false ∧ inside 0x3f20a7f6 (exactAt 0x3ed8ec51) 0 = false ∧
    entryOk 0xfd40a608 0x00d89169 = true ∧ entryOk 0xfd40a608 0x00d89168 = false := by decide +kernel

/-- The scaled quotient lies in its cell only for the spacing of the subnormal numbers. -/
theorem last_rejects : lastOk 250 25 12184538 = true ∧ lastOk 250 24 12184538 = false ∧
    lastOk 251 25 12184538 = false := by decide +kernel

end AsIf.CauchyCdf
