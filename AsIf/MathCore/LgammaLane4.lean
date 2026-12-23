import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def lh_8_0 : Marks := [
    ([],
      [(16616130, 1083493622, 65)])]

def lh_8_0h : List Nat := []

theorem lh_8_0_ok : rowsOk ⟨88, 805, 395, 208, 14, 24, 926, byPair 58 30 1⟩ 14 8 9 7 34 9 7 6 14 14 6 16383 0 0 16515072 18 16776704 [(0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(14, 8), (13, 8), (12, 8), (11, 8), (10, 8), (9, 8), (8, 8), (7, 8), (6, 8)] lh_8_0h lh_8_0 0 1 = true := by decide +kernel
theorem lh_8_0_hard : hardAll 12 true 63 8388608 lh_8_0h = true := by decide +kernel
theorem lh_8_0_runs : codes true 63 8388608 lh_8_0 = true := by decide +kernel

end AsIf.Lgamma
