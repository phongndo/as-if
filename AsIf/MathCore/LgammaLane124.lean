import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l9_2_5 : Marks := [
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [])]

def l9_2_5h : List Nat := []

theorem l9_2_5_ok : rowsOk ⟨80, 300, 251, 136, 12, 14, 424, byPair 58 39 2⟩ 12 24 9 7 9 0 2 7 10 12 7 115711 3 512 8192 13 16256 [(3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10)] [(10, 3), (9, 5), (8, 5), (7, 5), (6, 5), (5, 5), (4, 2)] l9_2_5h l9_2_5 60 64 = true := by decide +kernel
theorem l9_2_5_hard : hardAll 12 true 73 0 l9_2_5h = true := by decide +kernel
theorem l9_2_5_runs : codes true 73 0 l9_2_5 = true := by decide +kernel

def l9_3_0 : Marks := [
    ([(7, (.rows .cell .cell)), (12, (.rows .cell .cell)), (13, (.rows .cell .cell)), (18, (.rows .cell .cell)), (19, (.rows .cell .cell)),
      (20, (.rows .cell .cell)), (21, (.rows .cell .cell)), (22, (.rows .cell .cell)), (23, (.rows .cell .cell))],
      [(212911, 3308036073, 21), (1097686, 3309430011, 17), (1196017, 3309582319, 11), (1294257, 3309745758, 20), (1638369, 3310292522, 15)]),
    ([],
      [(3129292, 3312713068, 18)]),
    ([],
      []),
    ([],
      [])]

def l9_3_0h : List Nat := []

theorem l9_3_0_ok : rowsOk ⟨80, 380, 661, 341, 16, 14, 504, byPair 58 39 2⟩ 14 7 9 7 18 0 2 16 4 14 16 2080783 7 512 16256 7 16384 [(6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (7, 0), (7, 1), (7, 2), (7, 3), (7, 4)] [(4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] l9_3_0h l9_3_0 0 4 = true := by decide +kernel
theorem l9_3_0_hard : hardAll 12 true 73 0 l9_3_0h = true := by decide +kernel
theorem l9_3_0_runs : codes true 73 0 l9_3_0 = true := by decide +kernel

def l10_0_0 : Marks := [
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
      []),
    ([],
      [])]

def l10_0_0h : List Nat := []

theorem l10_0_0_ok : rowsOk ⟨80, 285, 431, 226, 14, 13, 410, byPair 58 38 2⟩ 14 7 9 7 14 0 2 11 3 14 11 1040391 7 1024 1 6 64 [(7, 0), (7, 1), (7, 2), (7, 3)] [(0, 6), (1, 4), (2, 4), (3, 4), (0, 1)] l10_0_0h l10_0_0 0 8 = true := by decide +kernel
theorem l10_0_0_hard : hardAll 12 true 74 0 l10_0_0h = true := by decide +kernel
theorem l10_0_0_runs : codes true 74 0 l10_0_0 = true := by decide +kernel

end AsIf.Lgamma
