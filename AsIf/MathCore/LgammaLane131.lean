import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l10_2_1 : Marks := [
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(2324144, 3321658535, 26)]),
    ([],
      []),
    ([(26, (.rows (.rows .cell .cell) .cell)), (28, (.rows (.rows .cell .cell) .cell))],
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

def l10_2_1h : List Nat := []

theorem l10_2_1_ok : rowsOk ⟨80, 275, 235, 128, 12, 13, 400, byPair 58 38 2⟩ 12 24 9 7 9 0 2 7 9 12 7 123391 4 1024 4096 12 8128 [(2, 8), (2, 9), (3, 8), (3, 9), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9)] [(9, 3), (8, 5), (7, 5), (6, 5), (5, 5), (4, 5), (3, 2)] l10_2_1h l10_2_1 13 26 = true := by decide +kernel
theorem l10_2_1_hard : hardAll 12 true 74 0 l10_2_1h = true := by decide +kernel
theorem l10_2_1_runs : codes true 74 0 l10_2_1 = true := by decide +kernel

end AsIf.Lgamma
