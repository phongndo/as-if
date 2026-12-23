import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l3_1_0 : Marks := [
    ([],
      [(30974, 3236208387, 1)]),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [])]

def l3_1_0h : List Nat := []

theorem l3_1_0_ok : rowsOk ⟨88, 285, 317, 169, 14, 20, 410, byPair 58 56 72⟩ 14 9 9 7 14 2 7 4 11 14 4 2047 0 8 128 15 32768 [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11)] [(4, 7), (5, 8), (6, 8), (7, 8), (8, 8), (9, 8), (10, 8), (11, 8), (4, 1)] l3_1_0h l3_1_0 0 8 = true := by decide +kernel
theorem l3_1_0_hard : hardAll 12 true 67 0 l3_1_0h = true := by decide +kernel
theorem l3_1_0_runs : codes true 67 0 l3_1_0 = true := by decide +kernel

end AsIf.Lgamma
