import AsIf.MathCore.AtOverAll
import AsIf.MathCore.AtOverCore

/-!
The checks behind `atan_over_xf` reject wrong facts. Each case is one of the real computations with one
thing changed, next to the unchanged one.
-/

namespace AsIf.AtOver
open Alg Packed Sweep MathCore

set_option Elab.async false

/-- The first two blocks of the binade 118, with the listed input 8421322. -/
def first : Run := ⟨false, 118, 25, 14, 8388608, 2, 8388608, 8421376, 425266328344587, 138027931456, 1, [8421322]⟩

theorem first_accepted : clears [first] = true := by decide +kernel
/-- The listed input is really close to a midpoint. -/
theorem needs_listed : clears [{ first with skip := [] }] = false := by decide +kernel
/-- A hundred times the distance is not true. -/
theorem needs_distance : clears [{ first with D := 100*first.D }] = false := by decide +kernel
/-- The first block of the binade 127. The bound of the last coefficient is checked in every block. -/
def second : Run := ⟨false, 127, 25, 12, 8388608, 1, 8388608, 8392704, 37228309111617, 15312463913041054925, 12578, []⟩
theorem needs_last : clears [second] = true ∧ clears [{ second with F := 0 }] = false := by decide +kernel
/-- `π/2` instead of the arctangent is wrong for this binade. -/
theorem needs_arctan : first.ok = true ∧ ({ first with inf := true } : Run).ok = false := by decide +kernel

/-- Half of the bound for the rest of the Taylor series is not enough. -/
theorem sizes_need_rest : ({ first with E := first.E/2 } : Run).ok = false := by decide +kernel
theorem sizes_need_margin : ({ first with D := first.E } : Run).ok = false := by decide +kernel
theorem sizes_need_blocks : ({ first with n := 1 } : Run).ok = false := by decide +kernel
theorem binade_checked : first.above (2^101) = true ∧ first.below (2^101) = true ∧
    ({ first with h := 24 } : Run).above (2^101) = false ∧ ({ first with h := 26 } : Run).below (2^101) = false := by
  decide +kernel

/-- An exponent field without its first run is not covered. For 253 the runs of the normal numbers are not enough. -/
theorem cover_needs_runs : chain (runs.filter fun u => Nat.beq u.b 130) (2^23) = true ∧
    chain ((runs.filter fun u => Nat.beq u.b 130).drop 1) (2^23) = false ∧
    chain (tops.filter fun u => Nat.beq u.h 24) (2^23) = false := by decide +kernel

/-- The rounded sum is wrong for every input in the table of the function. -/
theorem table_needed : (table.all fun p => !runOk (p.1 % 2^31)) = true := by decide +kernel

/-- For the input 8421322 of the binade 118 the distance alone is not enough. The arithmetic is. -/
theorem needs_run : pointFar 118 25 8421322 = false ∧ runOk (codeOf 118 8421322) = true := by decide +kernel

/-- A neighbour of the result is rejected. -/
theorem inside_rejects : inside 0x3f7fce07 (exactAt 0x3d44094b) 0 = true ∧
    inside 0x3f7fce08 (exactAt 0x3d44094b) 0 = false ∧ inside 0x3f7fce06 (exactAt 0x3d44094b) 0 = false := by
  decide +kernel

/-- The quotient of a listed significand lies in its cell only for the right spacing, and in the subnormal binade
only without the lower end of the normal one. -/
theorem far_rejects : farOk true 24 11799047 = true ∧ farOk true 25 11799047 = false ∧
    farOk false 24 14120171 = true ∧ farOk true 24 14120171 = false := by decide +kernel

end AsIf.AtOver

namespace AsIf.AtOver
open MathCore Program Stage EFT.Lane Sincos Model Real32
open Atan (cut atanHalf)

/-- A fourth of the error of the series cannot be proved. -/
theorem tail_needs_error : analyze cut tailOps [zHi, zLo]
    [(.sub (pair 72 74) (.poly atanHalf (pair 0 1)), (0, 1175*2^103))] = false := by decide +kernel

end AsIf.AtOver
