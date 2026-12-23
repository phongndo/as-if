import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l10_3_0 : Marks := [
    ([],
      [(81869, 3317691305, 18), (270301, 3318018063, 16), (704452, 3318777662, 19), (778225, 3318904232, 11), (1269703, 3319772822, 19)]),
    ([],
      []),
    ([],
      []),
    ([],
      [])]

def l10_3_0h : List Nat := []

theorem l10_3_0_ok : rowsOk ⟨80, 380, 661, 341, 16, 13, 505, byPair 58 38 2⟩ 14 7 9 7 18 0 2 16 3 14 16 2088967 8 1024 8128 6 8192 [(8, 0), (8, 1), (8, 2), (8, 3)] [(3, 4), (2, 4), (1, 4), (0, 8)] l10_3_0h l10_3_0 0 4 = true := by decide +kernel
theorem l10_3_0_hard : hardAll 12 true 74 0 l10_3_0h = true := by decide +kernel
theorem l10_3_0_runs : codes true 74 0 l10_3_0 = true := by decide +kernel

def l11_0_0 : Marks := [
    ([(2, (.rows .cell (.rows .cell (.rows .cell .cell)))),
      (12, (.rows .cell (.rows (.rows .cell (.rows .cell (.rows (.rows .cell (.rows .cell (.rows .cell .cell))) .cell))) .cell))),
      (13, (.rows .cell (.rows .cell (.rows .cell .cell)))), (14, (.rows .cell (.rows (.rows .cell .cell) .cell))),
      (15, (.rows .cell (.rows .cell (.rows .cell .cell)))), (26, (.rows .cell .cell)), (28, (.rows .cell (.rows .cell (.rows .cell .cell)))),
      (30, (.rows .cell .cell)), (31, (.rows .cell .cell))],
      [(163859, 3327705083, 12), (274459, 3327916984, 4), (774172, 3328877138, 3), (1060868, 3329429084, 27)]),
    ([(24, (.rows .cell .cell))],
      []),
    ([],
      []),
    ([],
      [])]

def l11_0_0h : List Nat := []

theorem l11_0_0_ok : rowsOk ⟨80, 380, 661, 341, 16, 12, 506, byPair 58 38 2⟩ 4 7 9 7 18 0 2 16 0 4 16 2093056 9 2048 1 5 32 [(1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0)] [(0, 31)] l11_0_0h l11_0_0 0 4 = true := by decide +kernel
theorem l11_0_0_hard : hardAll 12 true 75 0 l11_0_0h = true := by decide +kernel
theorem l11_0_0_runs : codes true 75 0 l11_0_0 = true := by decide +kernel

end AsIf.Lgamma
