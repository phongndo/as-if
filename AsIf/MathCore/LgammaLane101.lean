import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l8_1_2 : Marks := [
    ([],
      []),
    ([],
      [(3030213, 3302211938, 1)]),
    ([],
      []),
    ([],
      []),
    ([],
      [])]

def l8_1_2h : List Nat := []

theorem l8_1_2_ok : rowsOk ⟨80, 325, 283, 152, 12, 15, 448, byPair 58 39 2⟩ 12 24 9 7 10 0 2 8 11 12 8 231423 3 256 128 14 16384 [(3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11)] [(4, 1), (5, 5), (6, 5), (7, 5), (8, 5), (9, 5), (10, 5), (11, 3), (4, 1)] l8_1_2h l8_1_2 10 15 = true := by decide +kernel
theorem l8_1_2_hard : hardAll 12 true 72 0 l8_1_2h = true := by decide +kernel
theorem l8_1_2_runs : codes true 72 0 l8_1_2 = true := by decide +kernel

end AsIf.Lgamma
