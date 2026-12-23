import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l15_0_1 : Marks := [
    ([],
      []),
    ([],
      []),
    ([],
      [(2006880, 3367933156, 2)]),
    ([],
      []),
    ([],
      []),
    ([],
      [(2441498, 3368510746, 10)]),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(3007101, 3369265746, 1)]),
    ([],
      [(3026772, 3369292062, 3)]),
    ([],
      []),
    ([],
      [])]

def l15_0_1h : List Nat := []

theorem l15_0_1_ok : rowsOk ⟨80, 160, 235, 128, 14, 8, 291, byPair 58 37 2⟩ 14 24 9 7 9 0 2 7 4 14 7 130831 9 32768 1 7 128 [(9, 0), (9, 1), (9, 2), (9, 3), (9, 4)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (0, 1)] l15_0_1h l15_0_1 13 26 = true := by decide +kernel
theorem l15_0_1_hard : hardAll 12 true 79 0 l15_0_1h = true := by decide +kernel
theorem l15_0_1_runs : codes true 79 0 l15_0_1 = true := by decide +kernel

end AsIf.Lgamma
