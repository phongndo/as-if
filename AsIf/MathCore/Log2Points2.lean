import AsIf.MathCore.Log2Points

/-! The kernel evaluates `log2f` on the skipped inputs with results below 1. -/

namespace AsIf.Log2
open LogTools

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem points_ones_0 : (part (pairs ones) 60 0).all (pairOk [0]) = true := by decide +kernel
theorem points_ones_1 : (part (pairs ones) 60 1).all (pairOk [0]) = true := by decide +kernel
theorem points_ones_2 : (part (pairs ones) 60 2).all (pairOk [0]) = true := by decide +kernel
theorem points_ones_3 : (part (pairs ones) 60 3).all (pairOk [0]) = true := by decide +kernel

theorem points_ones : (pairs ones).all (pairOk [0]) = true :=
  of_parts 60 4 (by decide +kernel) fun i hi => match i, hi with
  | 0, _ => points_ones_0
  | 1, _ => points_ones_1
  | 2, _ => points_ones_2
  | 3, _ => points_ones_3

theorem points_halves_0 : (part (pairs halves) 60 0).all (pairOk [-1]) = true := by decide +kernel
theorem points_halves_1 : (part (pairs halves) 60 1).all (pairOk [-1]) = true := by decide +kernel
theorem points_halves_2 : (part (pairs halves) 60 2).all (pairOk [-1]) = true := by decide +kernel
theorem points_halves_3 : (part (pairs halves) 60 3).all (pairOk [-1]) = true := by decide +kernel
theorem points_halves_4 : (part (pairs halves) 60 4).all (pairOk [-1]) = true := by decide +kernel
theorem points_halves_5 : (part (pairs halves) 60 5).all (pairOk [-1]) = true := by decide +kernel

theorem points_halves : (pairs halves).all (pairOk [-1]) = true :=
  of_parts 60 6 (by decide +kernel) fun i hi => match i, hi with
  | 0, _ => points_halves_0
  | 1, _ => points_halves_1
  | 2, _ => points_halves_2
  | 3, _ => points_halves_3
  | 4, _ => points_halves_4
  | 5, _ => points_halves_5

end AsIf.Log2
