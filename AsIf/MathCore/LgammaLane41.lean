import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l4_1_0 : Marks := [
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

def l4_1_0h : List Nat := []

theorem l4_1_0_ok : rowsOk ⟨80, 234, 291, 156, 14, 19, 352, byPair 58 50 2⟩ 14 9 9 7 12 0 7 4 10 14 4 1023 0 16 128 14 16384 [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10)] [(4, 7), (5, 8), (6, 8), (7, 8), (8, 8), (9, 8), (10, 8), (4, 1)] l4_1_0h l4_1_0 0 14 = true := by decide +kernel
theorem l4_1_0_hard : hardAll 12 true 68 0 l4_1_0h = true := by decide +kernel
theorem l4_1_0_runs : codes true 68 0 l4_1_0 = true := by decide +kernel

end AsIf.Lgamma
