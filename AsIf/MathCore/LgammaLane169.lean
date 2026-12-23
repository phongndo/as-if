import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l14_0_1 : Marks := [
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

def l14_0_1h : List Nat := []

theorem l14_0_1_ok : rowsOk ⟨80, 175, 235, 128, 14, 9, 305, byPair 58 37 2⟩ 14 24 9 7 9 0 2 7 5 14 7 130591 8 16384 1 8 256 [(5, 3), (6, 3), (7, 3), (8, 0), (8, 1), (8, 2), (8, 3), (8, 4), (8, 5)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (0, 1)] l14_0_1h l14_0_1 12 24 = true := by decide +kernel
theorem l14_0_1_hard : hardAll 12 true 78 0 l14_0_1h = true := by decide +kernel
theorem l14_0_1_runs : codes true 78 0 l14_0_1 = true := by decide +kernel

end AsIf.Lgamma
