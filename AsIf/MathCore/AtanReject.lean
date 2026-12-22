import AsIf.MathCore.AtanAll
import AsIf.MathCore.AtanCore

/-!
The checks behind `atanf` reject wrong facts. Each case is one of the real computations with one
thing changed, next to the unchanged one.
-/

namespace AsIf.Atan
open Alg Packed Sweep MathCore

set_option Elab.async false

/-- The first 14 blocks of the second run of the binade 118, with the listed input 8601614. -/
def small : Run := ⟨118, 33, 14, 8388619, 14, 8388619, 8617995, 734474579001744, 2097539, [8601614]⟩

noncomputable def clears (u : Run) : Bool :=
  forceMoments (moments (28+6*u.k) u.k) fun s => u.clear scale s

theorem small_accepted : clears small = true := by decide +kernel
/-- The listed input is really close to a midpoint. -/
theorem needs_listed : clears { small with skip := [] } = false := by decide +kernel
/-- A hundred times the distance is not true. -/
theorem needs_distance : clears { small with D := 100*small.D } = false := by decide +kernel
/-- Midpoints of the next binade are not midpoints here. -/
theorem needs_spacing : clears { small with h := 34 } = false := by decide +kernel

theorem sizes_accept : small.ok scale = true := by decide +kernel
/-- Half of the bound for the rest of the Taylor series is not enough. -/
theorem sizes_need_rest : ({ small with E := small.E/2 } : Run).ok scale = false := by decide +kernel
theorem sizes_need_margin : ({ small with D := small.E } : Run).ok scale = false := by decide +kernel
theorem sizes_need_blocks : ({ small with n := 13 } : Run).ok scale = false := by decide +kernel
theorem sizes_need_spacing : ({ small with h := 34 } : Run).ok scale = false := by decide +kernel

/-- A binade without its first run is not covered. -/
theorem cover_needs_runs : chain (runs.filter fun u => Nat.beq u.b 118) (2^23) = true ∧
    chain ((runs.filter fun u => Nat.beq u.b 118).drop 1) (2^23) = false := by decide +kernel

/-- The rounded sum is wrong for every input in the table of the function. -/
theorem table_needed : (table.all fun p => !runOk p.1) = true := by decide +kernel

/-- For the input 8601614 of the binade 118 the distance alone is not enough. The arithmetic is. -/
theorem needs_run : pointFar small 8601614 = false ∧ runOk (codeOf 118 8601614) = true := by decide +kernel

/-- A neighbour of the result is rejected. -/
theorem inside_rejects : inside 0x3fc90fd9 (exactAt scale 0x4ae1e272) = true ∧
    inside 0x3fc90fda (exactAt scale 0x4ae1e272) = false ∧
    inside 0x3fc90fd8 (exactAt scale 0x4ae1e272) = false := by decide +kernel

/-- The sixth term of the series matters, and so does its sign. -/
theorem needs_terms : value (terms 5) 1 32 ≠ value (terms 6) 1 32 ∧
    2^64 < value (terms 5) 1 32 - value (terms 12) 1 32 ∧
    value (terms 6) 1 32 < value (terms 12) 1 32 := by decide +kernel

/-- The entries of the table are the arctangents of `n/8`, not of a neighbour. -/
theorem needs_entry : ¬ Model.Within (tableSum 3 - (steps.getD 4 0 : Rat)/U) (1/2^49) ∧
    Model.Within (tableSum 4 - (steps.getD 4 0 : Rat)/U) (1/2^49) := by
  unfold Model.Within
  decide +kernel

end AsIf.Atan
