import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l5_3_1 : Marks := [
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

def l5_3_1h : List Nat := []

theorem l5_3_1_ok : rowsOk ⟨80, 187, 161, 91, 14, 18, 306, byPair 58 45 2⟩ 14 6 9 7 10 0 4 3 5 14 3 31 0 32 261632 9 262144 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5)] [(5, 8), (4, 8), (3, 8), (2, 8), (1, 8), (0, 16)] l5_3_1h l5_3_1 18 32 = true := by decide +kernel
theorem l5_3_1_hard : hardAll 12 true 69 0 l5_3_1h = true := by decide +kernel
theorem l5_3_1_runs : codes true 69 0 l5_3_1 = true := by decide +kernel

end AsIf.Lgamma
