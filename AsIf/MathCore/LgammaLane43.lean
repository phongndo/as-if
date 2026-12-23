import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l4_2_0 : Marks := [
    ([],
      [(49229, 3252973870, 4)]),
    ([],
      [(547991, 3254011682, 14)]),
    ([],
      [(1103613, 3255416867, 3)]),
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
      [(5303252, 3261977304, 2), (5304172, 3261982601, 1)]),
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

def l4_2_0h : List Nat := []

theorem l4_2_0_ok : rowsOk ⟨80, 234, 295, 158, 12, 19, 352, byPair 58 50 2⟩ 12 14 9 7 12 0 7 5 12 12 5 4095 0 16 16384 16 65536 [(0, 10), (0, 11), (0, 12)] [(10, 3), (11, 10), (12, 6), (10, 1)] l4_2_0h l4_2_0 0 16 = true := by decide +kernel
theorem l4_2_0_hard : hardAll 12 true 68 0 l4_2_0h = true := by decide +kernel
theorem l4_2_0_runs : codes true 68 0 l4_2_0 = true := by decide +kernel

end AsIf.Lgamma
