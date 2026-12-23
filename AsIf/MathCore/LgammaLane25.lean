import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l1_49_0 : Marks := [
    ([],
      []),
    ([(63, (.cols .cell .cell))],
      [(8342842, 1068343789, 59), (8355699, 1071070843, 56)])]

def l1_49_0h : List Nat := []

theorem l1_49_0_ok : rowsOk ⟨88, 441, 343, 182, 14, 22, 563, byPair 58 18 42⟩ 14 8 9 7 20 8 7 4 12 14 4 4095 0 2 4128768 16 4194048 [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12)] [(12, 8), (11, 8), (10, 8), (9, 8), (8, 8), (7, 8), (6, 8), (5, 8)] l1_49_0h l1_49_0 0 2 = true := by decide +kernel
theorem l1_49_0_hard : hardAll 12 true 65 0 l1_49_0h = true := by decide +kernel
theorem l1_49_0_runs : codes true 65 0 l1_49_0 = true := by decide +kernel

end AsIf.Lgamma
