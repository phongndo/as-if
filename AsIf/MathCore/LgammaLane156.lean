import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l12_2_3 : Marks := [
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(5936761, 3344340308, 14)]),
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
      [(6753357, 3345246974, 19)]),
    ([],
      [(6829103, 3345331346, 19)]),
    ([],
      []),
    ([],
      []),
    ([],
      [])]

def l12_2_3h : List Nat := []

theorem l12_2_3_ok : rowsOk ⟨80, 225, 235, 128, 14, 11, 352, byPair 58 37 2⟩ 14 24 9 7 9 0 2 7 7 14 7 129151 6 4096 1024 10 2016 [(5, 5), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7)] [(7, 4), (6, 4), (5, 4), (4, 4), (3, 4)] l12_2_3h l12_2_3 42 56 = true := by decide +kernel
theorem l12_2_3_hard : hardAll 12 true 76 0 l12_2_3h = true := by decide +kernel
theorem l12_2_3_runs : codes true 76 0 l12_2_3 = true := by decide +kernel

end AsIf.Lgamma
