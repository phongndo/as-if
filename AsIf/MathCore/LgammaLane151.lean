import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l12_1_3 : Marks := [
    ([],
      [(5521520, 3343881246, 13)]),
    ([],
      []),
    ([],
      []),
    ([],
      [(5913598, 3344314825, 0)]),
    ([],
      []),
    ([],
      []),
    ([],
      [(6406436, 3344860946, 8)]),
    ([],
      []),
    ([],
      []),
    ([],
      [(6774877, 3345270442, 14)]),
    ([],
      []),
    ([],
      []),
    ([],
      [(7178985, 3345721652, 3)]),
    ([],
      [])]

def l12_1_3h : List Nat := []

theorem l12_1_3_ok : rowsOk ⟨80, 225, 235, 128, 14, 11, 352, byPair 58 37 2⟩ 14 24 9 7 9 0 2 7 7 14 7 129151 6 4096 32 10 1024 [(2, 7), (3, 7), (4, 7), (5, 7), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7)] [(3, 3), (4, 4), (5, 4), (6, 4), (7, 4), (3, 1)] l12_1_3h l12_1_3 42 56 = true := by decide +kernel
theorem l12_1_3_hard : hardAll 12 true 76 0 l12_1_3h = true := by decide +kernel
theorem l12_1_3_runs : codes true 76 0 l12_1_3 = true := by decide +kernel

end AsIf.Lgamma
