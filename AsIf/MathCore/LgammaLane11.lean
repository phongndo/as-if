import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l0_12_0 : Marks := [
    ([],
      [(8293292, 1081270419, 59)])]

def l0_12_0h : List Nat := []

theorem l0_12_0_ok : rowsOk ⟨88, 550, 369, 195, 14, 23, 672, byPair 58 30 30⟩ 14 8 9 7 24 9 7 5 13 14 5 8191 0 1 8257536 17 8388096 [(0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13)] [(13, 8), (12, 8), (11, 8), (10, 8), (9, 8), (8, 8), (7, 8), (6, 8)] l0_12_0h l0_12_0 0 1 = true := by decide +kernel
theorem l0_12_0_hard : hardAll 12 true 64 0 l0_12_0h = true := by decide +kernel
theorem l0_12_0_runs : codes true 64 0 l0_12_0 = true := by decide +kernel

end AsIf.Lgamma
