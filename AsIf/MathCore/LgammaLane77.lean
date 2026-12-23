import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l6_2_0 : Marks := [
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(486177, 3277543810, 36)]),
    ([],
      []),
    ([],
      [(727150, 3278068759, 39), (760100, 3278104961, 33)]),
    ([],
      []),
    ([],
      []),
    ([],
      [(1123911, 3278914855, 38)])]

def l6_2_0h : List Nat := [84974, 875243, 1156840]

theorem l6_2_0_ok : rowsOk ⟨80, 375, 317, 169, 12, 17, 496, byPair 58 42 2⟩ 12 24 9 7 9 0 4 5 13 12 5 8191 0 64 65536 16 130816 [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13)] [(13, 3), (12, 5), (11, 5), (10, 5), (9, 5), (8, 5), (7, 5), (6, 5), (5, 2)] l6_2_0h l6_2_0 0 9 = true := by decide +kernel
theorem l6_2_0_hard : hardAll 12 true 70 0 l6_2_0h = true := by decide +kernel
theorem l6_2_0_runs : codes true 70 0 l6_2_0 = true := by decide +kernel

end AsIf.Lgamma
