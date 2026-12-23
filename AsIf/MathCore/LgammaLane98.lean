import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l7_2_6 : Marks := [
    ([],
      []),
    ([],
      [])]

def l7_2_6h : List Nat := []

theorem l7_2_6_ok : rowsOk ⟨80, 350, 295, 158, 12, 16, 472, byPair 58 40 2⟩ 12 24 9 7 10 0 4 8 12 12 8 200703 2 128 32768 15 65280 [(0, 9), (0, 11), (0, 12), (1, 9), (1, 10), (1, 12), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12)] [(12, 3), (11, 5), (10, 5), (9, 5), (8, 5), (7, 5), (6, 5), (5, 2)] l7_2_6h l7_2_6 30 32 = true := by decide +kernel
theorem l7_2_6_hard : hardAll 12 true 71 0 l7_2_6h = true := by decide +kernel
theorem l7_2_6_runs : codes true 71 0 l7_2_6 = true := by decide +kernel

def l7_3_0 : Marks := [
    ([(15, (.rows (.rows .cell (.rows .cell .cell)) .cell)), (19, (.rows .cell (.rows .cell .cell))), (20, (.rows .cell (.rows .cell .cell))),
      (21, (.rows (.rows .cell (.rows .cell .cell)) .cell)), (23, (.rows .cell (.rows .cell .cell))),
      (25, (.rows (.rows .cell (.rows .cell .cell)) (.rows .cell .cell))),
      (26, (.rows (.rows (.rows .cell (.rows .cell .cell)) .cell) (.rows .cell .cell)))],
      [(917338, 3289106578, 25)]),
    ([],
      []),
    ([],
      []),
    ([],
      [])]

def l7_3_0h : List Nat := []

theorem l7_3_0_ok : rowsOk ⟨80, 380, 661, 341, 16, 16, 502, byPair 58 40 2⟩ 14 6 9 7 18 0 4 16 5 14 16 2031647 5 128 65280 8 65536 [(1, 5), (2, 2), (2, 4), (2, 5), (3, 2), (3, 3), (3, 4), (3, 5), (4, 2), (4, 3), (4, 4), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5)] [(5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] l7_3_0h l7_3_0 0 4 = true := by decide +kernel
theorem l7_3_0_hard : hardAll 12 true 71 0 l7_3_0h = true := by decide +kernel
theorem l7_3_0_runs : codes true 71 0 l7_3_0 = true := by decide +kernel

def l8_0_0 : Marks := [
    ([(2, (.rows .cell .cell)), (3, (.rows (.rows .cell .cell) .cell)), (4, (.rows .cell .cell)), (5, (.rows .cell .cell)),
      (7, (.rows .cell .cell)), (8, (.rows (.rows .cell .cell) .cell)), (10, (.rows (.rows .cell .cell) .cell))],
      [(393296, 3298394913, 3), (1736819, 3300300851, 1)]),
    ([],
      []),
    ([],
      []),
    ([],
      [])]

def l8_0_0h : List Nat := []

theorem l8_0_0_ok : rowsOk ⟨80, 380, 661, 341, 16, 15, 503, byPair 58 39 2⟩ 14 6 9 7 18 0 2 16 4 14 16 2064399 6 256 1 7 128 [(4, 2), (4, 3), (4, 4), (5, 2), (5, 3), (5, 4), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (0, 1)] l8_0_0h l8_0_0 0 4 = true := by decide +kernel
theorem l8_0_0_hard : hardAll 12 true 72 0 l8_0_0h = true := by decide +kernel
theorem l8_0_0_runs : codes true 72 0 l8_0_0 = true := by decide +kernel

end AsIf.Lgamma
