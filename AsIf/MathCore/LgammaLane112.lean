import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l8_2_6 : Marks := [
    ([],
      []),
    ([],
      [])]

def l8_2_6h : List Nat := []

theorem l8_2_6_ok : rowsOk ⟨80, 325, 283, 152, 12, 15, 448, byPair 58 39 2⟩ 12 24 9 7 10 0 2 8 11 12 8 231423 3 256 16384 14 32640 [(0, 7), (0, 11), (1, 7), (1, 10), (1, 11), (2, 7), (2, 9), (2, 10), (2, 11), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11)] [(11, 3), (10, 5), (9, 5), (8, 5), (7, 5), (6, 5), (5, 5), (4, 2)] l8_2_6h l8_2_6 30 32 = true := by decide +kernel
theorem l8_2_6_hard : hardAll 12 true 72 0 l8_2_6h = true := by decide +kernel
theorem l8_2_6_runs : codes true 72 0 l8_2_6 = true := by decide +kernel

def l8_3_0 : Marks := [
    ([(15, (.rows (.rows .cell .cell) .cell)), (17, (.rows (.rows .cell .cell) .cell)), (18, (.rows .cell .cell)), (21, (.rows .cell .cell)),
      (22, (.rows (.rows .cell .cell) .cell)), (24, (.rows (.rows .cell .cell) .cell))],
      [(360383, 3298347208, 20), (425982, 3298410411, 1)]),
    ([],
      []),
    ([],
      []),
    ([],
      [])]

def l8_3_0h : List Nat := []

theorem l8_3_0_ok : rowsOk ⟨80, 380, 661, 341, 16, 15, 503, byPair 58 39 2⟩ 14 6 9 7 18 0 2 16 4 14 16 2064399 6 256 32640 7 32768 [(4, 2), (4, 3), (4, 4), (5, 2), (5, 3), (5, 4), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4)] [(4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] l8_3_0h l8_3_0 0 4 = true := by decide +kernel
theorem l8_3_0_hard : hardAll 12 true 72 0 l8_3_0h = true := by decide +kernel
theorem l8_3_0_runs : codes true 72 0 l8_3_0 = true := by decide +kernel

def l9_0_0 : Marks := [
    ([(2, (.rows .cell .cell)), (6, (.rows .cell .cell)), (8, (.rows .cell .cell)), (9, (.rows .cell .cell)), (11, (.rows .cell .cell)),
      (17, (.rows .cell .cell))],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(6717455, 3316108118, 8)])]

def l9_0_0h : List Nat := []

theorem l9_0_0_ok : rowsOk ⟨80, 380, 661, 341, 16, 14, 504, byPair 58 39 2⟩ 14 6 9 7 18 0 2 16 3 14 16 2080775 7 512 1 6 64 [(6, 0), (6, 1), (6, 2), (6, 3), (7, 0), (7, 1), (7, 2), (7, 3)] [(0, 6), (1, 4), (2, 4), (3, 4), (0, 1)] l9_0_0h l9_0_0 0 4 = true := by decide +kernel
theorem l9_0_0_hard : hardAll 12 true 73 0 l9_0_0h = true := by decide +kernel
theorem l9_0_0_runs : codes true 73 0 l9_0_0 = true := by decide +kernel

end AsIf.Lgamma
