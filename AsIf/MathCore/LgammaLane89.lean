import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l7_1_4 : Marks := [
    ([],
      []),
    ([],
      [(5581478, 3295209235, 8), (5649717, 3295303991, 7), (5702895, 3295337606, 24)]),
    ([],
      []),
    ([],
      [(6058128, 3295861545, 1)]),
    ([],
      [])]

def l7_1_4h : List Nat := [5922470]

theorem l7_1_4_ok : rowsOk ⟨80, 350, 295, 158, 12, 16, 472, byPair 58 40 2⟩ 12 24 9 7 10 0 4 8 12 12 8 200703 2 128 128 15 32768 [(0, 12), (1, 12), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12)] [(4, 1), (5, 5), (6, 5), (7, 5), (8, 5), (9, 5), (10, 5), (11, 5), (12, 3), (4, 1)] l7_1_4h l7_1_4 20 25 = true := by decide +kernel
theorem l7_1_4_hard : hardAll 12 true 71 0 l7_1_4h = true := by decide +kernel
theorem l7_1_4_runs : codes true 71 0 l7_1_4 = true := by decide +kernel

end AsIf.Lgamma
