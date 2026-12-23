import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l2_11_0 : Marks := [
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([(29, (.cols (.cols .cell .cell) .cell))],
      [])]

def l2_11_0h : List Nat := []

theorem l2_11_0_ok : rowsOk ⟨88, 360, 135, 78, 14, 21, 484, byPair 58 18 66⟩ 14 4 9 7 17 6 7 3 4 14 3 15 0 4 2096896 8 2097152 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)] [(4, 8), (3, 8), (2, 8), (1, 8), (0, 16)] l2_11_0h l2_11_0 0 4 = true := by decide +kernel
theorem l2_11_0_hard : hardAll 12 true 66 0 l2_11_0h = true := by decide +kernel
theorem l2_11_0_runs : codes true 66 0 l2_11_0 = true := by decide +kernel

def l3_0_0 : Marks := [
    ([(19, (.cols .cell .cell)), (20, (.cols .cell .gone))],
      [(26, 961044519, 19)]),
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

def l3_0_0h : List Nat := []

theorem l3_0_0_ok : rowsOk ⟨88, 285, 109, 65, 14, 20, 410, byPair 58 56 72⟩ 14 4 9 7 14 2 7 3 3 14 3 7 0 8 1 7 128 [(0, 0), (0, 1), (0, 2), (0, 3)] [(0, 14), (1, 8), (2, 8), (3, 8), (0, 1)] l3_0_0h l3_0_0 0 8 = true := by decide +kernel
theorem l3_0_0_hard : hardAll 12 true 67 0 l3_0_0h = true := by decide +kernel
theorem l3_0_0_runs : codes true 67 0 l3_0_0 = true := by decide +kernel

end AsIf.Lgamma
