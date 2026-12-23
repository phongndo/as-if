import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l1_50_0 : Marks := [
    ([],
      []),
    ([],
      [])]

def l1_50_0h : List Nat := []

theorem l1_50_0_ok : rowsOk ⟨88, 441, 135, 78, 14, 22, 563, byPair 58 18 42⟩ 14 4 9 7 20 8 7 3 4 14 3 15 0 2 4194048 8 4194304 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)] [(4, 8), (3, 8), (2, 8), (1, 8), (0, 16)] l1_50_0h l1_50_0 0 2 = true := by decide +kernel
theorem l1_50_0_hard : hardAll 12 true 65 0 l1_50_0h = true := by decide +kernel
theorem l1_50_0_runs : codes true 65 0 l1_50_0 = true := by decide +kernel

def l2_0_0 : Marks := [
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([(2, (.cols .cell .cell))],
      [])]

def l2_0_0h : List Nat := []

theorem l2_0_0_ok : rowsOk ⟨88, 360, 135, 78, 14, 21, 484, byPair 58 18 66⟩ 14 4 9 7 17 6 7 3 4 14 3 15 0 4 1 8 256 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)] [(0, 14), (1, 8), (2, 8), (3, 8), (4, 8), (0, 1)] l2_0_0h l2_0_0 0 4 = true := by decide +kernel
theorem l2_0_0_hard : hardAll 12 true 66 0 l2_0_0h = true := by decide +kernel
theorem l2_0_0_runs : codes true 66 0 l2_0_0 = true := by decide +kernel

end AsIf.Lgamma
