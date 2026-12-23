import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l0_13_0 : Marks := [
    ([],
      [])]

def l0_13_0h : List Nat := []

theorem l0_13_0_ok : rowsOk ⟨88, 550, 161, 91, 14, 23, 672, byPair 58 30 30⟩ 14 4 9 7 24 9 7 3 5 14 3 31 0 1 8388096 9 8388608 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5)] [(5, 8), (4, 8), (3, 8), (2, 8), (1, 8), (0, 16)] l0_13_0h l0_13_0 0 1 = true := by decide +kernel
theorem l0_13_0_hard : hardAll 12 true 64 0 l0_13_0h = true := by decide +kernel
theorem l0_13_0_runs : codes true 64 0 l0_13_0 = true := by decide +kernel

def l1_0_0 : Marks := [
    ([],
      []),
    ([],
      [])]

def l1_0_0h : List Nat := []

theorem l1_0_0_ok : rowsOk ⟨88, 441, 135, 78, 14, 22, 563, byPair 58 18 42⟩ 14 4 9 7 20 8 7 3 4 14 3 15 0 2 1 8 256 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)] [(0, 14), (1, 8), (2, 8), (3, 8), (4, 8), (0, 1)] l1_0_0h l1_0_0 0 2 = true := by decide +kernel
theorem l1_0_0_hard : hardAll 12 true 65 0 l1_0_0h = true := by decide +kernel
theorem l1_0_0_runs : codes true 65 0 l1_0_0 = true := by decide +kernel

end AsIf.Lgamma
