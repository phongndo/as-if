import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l11_1_2 : Marks := [
    ([],
      []),
    ([],
      [(3331400, 3332085616, 3)]),
    ([],
      [(3449475, 3332202857, 7)]),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(4080546, 3332833734, 5), (4138939, 3332892515, 1)]),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [])]

def l11_1_2h : List Nat := []

theorem l11_1_2_ok : rowsOk ⟨80, 250, 239, 130, 14, 12, 376, byPair 58 38 2⟩ 14 24 9 7 9 0 2 7 8 14 7 127231 5 2048 32 11 2048 [(5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8)] [(3, 3), (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (3, 1)] l11_1_2h l11_1_2 24 36 = true := by decide +kernel
theorem l11_1_2_hard : hardAll 12 true 75 0 l11_1_2h = true := by decide +kernel
theorem l11_1_2_runs : codes true 75 0 l11_1_2 = true := by decide +kernel

end AsIf.Lgamma
