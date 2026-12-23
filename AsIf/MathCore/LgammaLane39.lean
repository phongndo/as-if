import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l3_11_0 : Marks := [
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

def l3_11_0h : List Nat := []

theorem l3_11_0_ok : rowsOk ⟨88, 285, 135, 78, 14, 20, 410, byPair 58 56 72⟩ 14 5 9 7 14 2 7 3 4 14 3 15 0 8 1048320 8 1048576 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)] [(4, 8), (3, 8), (2, 8), (1, 8), (0, 16)] l3_11_0h l3_11_0 0 8 = true := by decide +kernel
theorem l3_11_0_hard : hardAll 12 true 67 0 l3_11_0h = true := by decide +kernel
theorem l3_11_0_runs : codes true 67 0 l3_11_0 = true := by decide +kernel

end AsIf.Lgamma
