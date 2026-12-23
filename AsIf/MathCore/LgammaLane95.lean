import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l7_2_3 : Marks := [
    ([],
      [(4098885, 3293252483, 34)]),
    ([],
      [(4316894, 3293524186, 25)]),
    ([],
      []),
    ([],
      []),
    ([],
      [(5147200, 3294639758, 34)])]

def l7_2_3h : List Nat := [4889844, 4891828]

theorem l7_2_3_ok : rowsOk ⟨80, 350, 295, 158, 12, 16, 472, byPair 58 40 2⟩ 12 24 9 7 10 0 4 8 12 12 8 200703 2 128 32768 15 65280 [(0, 9), (0, 11), (0, 12), (1, 9), (1, 10), (1, 12), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12)] [(12, 3), (11, 5), (10, 5), (9, 5), (8, 5), (7, 5), (6, 5), (5, 2)] l7_2_3h l7_2_3 15 20 = true := by decide +kernel
theorem l7_2_3_hard : hardAll 12 true 71 0 l7_2_3h = true := by decide +kernel
theorem l7_2_3_runs : codes true 71 0 l7_2_3 = true := by decide +kernel

end AsIf.Lgamma
