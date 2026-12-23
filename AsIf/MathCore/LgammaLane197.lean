import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l16_1_1 : Marks := [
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
      [(2603643, 3378067748, 4)]),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(3124681, 3378809219, 18)]),
    ([],
      []),
    ([],
      [])]

def l16_1_1h : List Nat := []

theorem l16_1_1_ok : rowsOk ⟨80, 160, 235, 128, 14, 7, 292, byPair 58 35 2⟩ 14 24 9 7 9 0 1 7 3 14 7 130951 10 65536 64 6 128 [(8, 3), (9, 3), (10, 0), (10, 1), (10, 2), (10, 3)] [(3, 4), (2, 4), (1, 4), (0, 8)] l16_1_1h l16_1_1 13 26 = true := by decide +kernel
theorem l16_1_1_hard : hardAll 12 true 80 0 l16_1_1h = true := by decide +kernel
theorem l16_1_1_runs : codes true 80 0 l16_1_1 = true := by decide +kernel

end AsIf.Lgamma
