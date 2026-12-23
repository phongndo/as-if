import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l6_2_7 : Marks := [
    ([],
      [(8334398, 3287718814, 38)])]

def l6_2_7h : List Nat := []

theorem l6_2_7_ok : rowsOk ⟨80, 375, 317, 169, 12, 17, 496, byPair 58 42 2⟩ 12 24 9 7 9 0 4 5 13 12 5 8191 0 64 65536 16 130816 [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13)] [(13, 3), (12, 5), (11, 5), (10, 5), (9, 5), (8, 5), (7, 5), (6, 5), (5, 2)] l6_2_7h l6_2_7 63 64 = true := by decide +kernel
theorem l6_2_7_hard : hardAll 12 true 70 0 l6_2_7h = true := by decide +kernel
theorem l6_2_7_runs : codes true 70 0 l6_2_7 = true := by decide +kernel

def l6_3_0 : Marks := [
    ([(19, (.rows .cell (.rows .cell (.rows (.rows .cell .cell) .cell)))), (21, (.rows .cell (.rows .cell .cell))), (25, (.rows .cell .cell)),
      (26, (.rows .cell (.rows .cell (.rows .cell .cell)))), (27, (.rows .cell (.rows .cell .cell)))],
      [(130976, 3276414673, 21), (392968, 3277026681, 27), (393021, 3277011037, 26), (524063, 3277296879, 27), (2097125, 3280246688, 14)]),
    ([],
      []),
    ([],
      []),
    ([],
      [])]

def l6_3_0h : List Nat := []

theorem l6_3_0_ok : rowsOk ⟨80, 380, 619, 320, 15, 17, 501, byPair 58 42 2⟩ 14 6 9 7 18 0 4 15 5 14 15 1966111 4 64 130816 8 131072 [(0, 3), (1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5)] [(5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] l6_3_0h l6_3_0 0 4 = true := by decide +kernel
theorem l6_3_0_hard : hardAll 12 true 70 0 l6_3_0h = true := by decide +kernel
theorem l6_3_0_runs : codes true 70 0 l6_3_0 = true := by decide +kernel

def l7_0_0 : Marks := [
    ([(1, (.rows (.rows .cell (.rows .cell .cell)) .cell)), (2, (.rows .cell (.rows .cell .cell))),
      (3, (.rows (.rows .cell (.rows .cell .cell)) (.rows .cell .cell))),
      (4, (.rows (.rows (.rows .cell (.rows .cell .cell)) .cell) (.rows .cell .cell))),
      (5, (.rows (.rows .cell (.rows .cell .cell)) (.rows .cell .cell))), (6, (.rows .cell (.rows .cell .cell))),
      (7, (.rows (.rows (.rows .cell (.rows .cell .cell)) .cell) .cell)), (9, (.rows .cell (.rows .cell .cell))),
      (12, (.rows .cell (.rows .cell .cell))), (13, (.rows .cell (.rows .cell .cell))),
      (15, (.rows (.rows .cell (.rows (.rows .cell .cell) .cell)) .cell)), (17, (.rows .cell (.rows .cell .cell))),
      (22, (.rows .cell (.rows .cell .cell)))],
      [(96, 3287609724, 2), (655486, 3288778336, 1), (786488, 3288926774, 5), (852031, 3289009793, 4), (983104, 3289172559, 4),
      (1245196, 3289471448, 14), (1900583, 3290314415, 7), (2031740, 3290499469, 1)]),
    ([],
      []),
    ([],
      []),
    ([],
      [])]

def l7_0_0h : List Nat := []

theorem l7_0_0_ok : rowsOk ⟨80, 380, 619, 320, 15, 16, 502, byPair 58 40 2⟩ 14 6 9 7 18 0 4 15 4 14 15 2031631 5 128 1 7 128 [(1, 1), (1, 3), (1, 4), (2, 0), (2, 1), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (0, 1)] l7_0_0h l7_0_0 0 4 = true := by decide +kernel
theorem l7_0_0_hard : hardAll 12 true 71 0 l7_0_0h = true := by decide +kernel
theorem l7_0_0_runs : codes true 71 0 l7_0_0 = true := by decide +kernel

end AsIf.Lgamma
