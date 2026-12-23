import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l5_1_6 : Marks := [
    ([],
      [(6374876, 3274461673, 3)]),
    ([],
      []),
    ([],
      [(6883754, 3274968269, 5)]),
    ([],
      [])]

def l5_1_6h : List Nat := [6384008, 6398003]

theorem l5_1_6_ok : rowsOk ⟨80, 400, 339, 180, 12, 18, 519, byPair 58 45 2⟩ 12 24 9 7 10 0 4 5 14 12 5 16383 0 32 256 17 131072 [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(5, 1), (6, 5), (7, 5), (8, 5), (9, 5), (10, 5), (11, 5), (12, 5), (13, 5), (14, 3), (5, 1)] l5_1_6h l5_1_6 24 28 = true := by decide +kernel
theorem l5_1_6_hard : hardAll 12 true 69 0 l5_1_6h = true := by decide +kernel
theorem l5_1_6_runs : codes true 69 0 l5_1_6 = true := by decide +kernel

end AsIf.Lgamma
