import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l5_2_3 : Marks := [
    ([],
      []),
    ([],
      [(4333640, 3272447776, 39)]),
    ([],
      []),
    ([],
      []),
    ([],
      [])]

def l5_2_3h : List Nat := [4696365, 4696959, 4871315]

theorem l5_2_3_ok : rowsOk ⟨80, 400, 339, 180, 12, 18, 519, byPair 58 45 2⟩ 12 24 9 7 10 0 4 5 14 12 5 16383 0 32 131072 17 261632 [(0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(14, 3), (13, 5), (12, 5), (11, 5), (10, 5), (9, 5), (8, 5), (7, 5), (6, 2)] l5_2_3h l5_2_3 15 20 = true := by decide +kernel
theorem l5_2_3_hard : hardAll 12 true 69 0 l5_2_3h = true := by decide +kernel
theorem l5_2_3_runs : codes true 69 0 l5_2_3 = true := by decide +kernel

end AsIf.Lgamma
