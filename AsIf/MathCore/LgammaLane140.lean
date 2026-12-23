import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l11_1_4 : Marks := [
    ([],
      [(6330005, 3335113300, 2)]),
    ([],
      [(6435072, 3335220053, 12)]),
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
      [(7566820, 3336385319, 3)]),
    ([],
      []),
    ([],
      [])]

def l11_1_4h : List Nat := []

theorem l11_1_4_ok : rowsOk ⟨80, 250, 239, 130, 14, 12, 376, byPair 58 38 2⟩ 14 24 9 7 9 0 2 7 8 14 7 127231 5 2048 32 11 2048 [(5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8)] [(3, 3), (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (3, 1)] l11_1_4h l11_1_4 48 60 = true := by decide +kernel
theorem l11_1_4_hard : hardAll 12 true 75 0 l11_1_4h = true := by decide +kernel
theorem l11_1_4_runs : codes true 75 0 l11_1_4 = true := by decide +kernel

end AsIf.Lgamma
