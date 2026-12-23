import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l6_0_0 : Marks := [
    ([(1, (.rows .cell .cell)), (5, (.rows .cell (.rows .cell .cell))), (6, (.rows .cell .cell)), (7, (.rows .cell (.rows .cell .cell))),
      (8, (.rows .cell (.rows .cell (.rows .cell (.rows .cell .cell))))), (10, (.rows .cell (.rows .cell (.rows .cell (.rows .cell .cell))))),
      (11, .cell), (15, (.rows .cell (.rows .cell (.rows .cell .cell))))],
      [(786653, 3277852565, 2), (1179863, 3278691568, 2), (1703966, 3279695619, 13), (1704022, 3279764760, 7)]),
    ([(6, (.rows .cell .cell))],
      []),
    ([],
      []),
    ([],
      [])]

def l6_0_0h : List Nat := []

theorem l6_0_0_ok : rowsOk ⟨80, 380, 619, 320, 15, 17, 501, byPair 58 42 2⟩ 14 6 9 7 18 0 4 15 5 14 15 1966111 4 64 1 8 256 [(0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (2, 4), (2, 5), (3, 0), (3, 2), (3, 3), (3, 4), (3, 5), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (0, 1)] l6_0_0h l6_0_0 0 4 = true := by decide +kernel
theorem l6_0_0_hard : hardAll 12 true 70 0 l6_0_0h = true := by decide +kernel
theorem l6_0_0_runs : codes true 70 0 l6_0_0 = true := by decide +kernel

end AsIf.Lgamma
