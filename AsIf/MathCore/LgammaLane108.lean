import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l8_2_2 : Marks := [
    ([],
      [(2748845, 3301792251, 24)]),
    ([],
      []),
    ([],
      [(3260607, 3302549778, 34)]),
    ([],
      [(3604172, 3303026782, 6)]),
    ([],
      [(3752621, 3303274960, 34)])]

def l8_2_2h : List Nat := []

theorem l8_2_2_ok : rowsOk ⟨80, 325, 283, 152, 12, 15, 448, byPair 58 39 2⟩ 12 24 9 7 10 0 2 8 11 12 8 231423 3 256 16384 14 32640 [(0, 7), (0, 11), (1, 7), (1, 10), (1, 11), (2, 7), (2, 9), (2, 10), (2, 11), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11)] [(11, 3), (10, 5), (9, 5), (8, 5), (7, 5), (6, 5), (5, 5), (4, 2)] l8_2_2h l8_2_2 10 15 = true := by decide +kernel
theorem l8_2_2_hard : hardAll 12 true 72 0 l8_2_2h = true := by decide +kernel
theorem l8_2_2_runs : codes true 72 0 l8_2_2 = true := by decide +kernel

end AsIf.Lgamma
