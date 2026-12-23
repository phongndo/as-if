import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l13_2_4 : Marks := [
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [])]

def l13_2_4h : List Nat := []

theorem l13_2_4_ok : rowsOk ⟨80, 200, 235, 128, 14, 10, 328, byPair 58 37 2⟩ 14 24 9 7 9 0 2 7 6 14 7 130111 7 8192 512 9 992 [(7, 3), (7, 4), (7, 5), (7, 6)] [(6, 4), (5, 4), (4, 4), (3, 4)] l13_2_4h l13_2_4 60 64 = true := by decide +kernel
theorem l13_2_4_hard : hardAll 12 true 77 0 l13_2_4h = true := by decide +kernel
theorem l13_2_4_runs : codes true 77 0 l13_2_4 = true := by decide +kernel

def l13_3_0 : Marks := [
    ([(16, (.rows .cell .cell)), (27, (.rows .cell .cell))],
      [(59389, 3347132903, 2)]),
    ([(6, (.rows .cell .cell)), (16, (.rows .cell .cell))],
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

def l13_3_0h : List Nat := []

theorem l13_3_0_ok : rowsOk ⟨80, 285, 431, 226, 11, 10, 413, byPair 58 37 2⟩ 4 9 9 7 14 0 2 11 0 4 11 1047552 10 8192 992 5 1024 [(9, 0), (10, 0)] [(0, 32)] l13_3_0h l13_3_0 0 8 = true := by decide +kernel
theorem l13_3_0_hard : hardAll 12 true 77 0 l13_3_0h = true := by decide +kernel
theorem l13_3_0_runs : codes true 77 0 l13_3_0 = true := by decide +kernel

end AsIf.Lgamma
