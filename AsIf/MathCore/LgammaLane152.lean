import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l12_1_4 : Marks := [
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
      [])]

def l12_1_4h : List Nat := []

theorem l12_1_4_ok : rowsOk ⟨80, 225, 235, 128, 14, 11, 352, byPair 58 37 2⟩ 14 24 9 7 9 0 2 7 7 14 7 129151 6 4096 32 10 1024 [(2, 7), (3, 7), (4, 7), (5, 7), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7)] [(3, 3), (4, 4), (5, 4), (6, 4), (7, 4), (3, 1)] l12_1_4h l12_1_4 56 64 = true := by decide +kernel
theorem l12_1_4_hard : hardAll 12 true 76 0 l12_1_4h = true := by decide +kernel
theorem l12_1_4_runs : codes true 76 0 l12_1_4 = true := by decide +kernel

end AsIf.Lgamma
