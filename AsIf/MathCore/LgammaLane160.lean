import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l13_1_2 : Marks := [
    ([],
      []),
    ([],
      []),
    ([],
      [(4039129, 3351721846, 1)]),
    ([],
      []),
    ([],
      [(4258285, 3351979706, 1)]),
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
      []),
    ([],
      []),
    ([],
      [(5469546, 3353413206, 3)])]

def l13_1_2h : List Nat := []

theorem l13_1_2_ok : rowsOk ⟨80, 200, 235, 128, 14, 10, 328, byPair 58 37 2⟩ 14 24 9 7 9 0 2 7 6 14 7 130111 7 8192 16 9 512 [(7, 2), (7, 3), (7, 4), (7, 5), (7, 6)] [(2, 3), (3, 4), (4, 4), (5, 4), (6, 4), (2, 1)] l13_1_2h l13_1_2 28 42 = true := by decide +kernel
theorem l13_1_2_hard : hardAll 12 true 77 0 l13_1_2h = true := by decide +kernel
theorem l13_1_2_runs : codes true 77 0 l13_1_2 = true := by decide +kernel

end AsIf.Lgamma
