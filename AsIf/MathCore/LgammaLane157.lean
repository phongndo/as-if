import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l12_2_4 : Marks := [
    ([],
      [(7446488, 3346020053, 0)]),
    ([],
      []),
    ([],
      []),
    ([],
      [(7763100, 3346375489, 18)]),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [])]

def l12_2_4h : List Nat := []

theorem l12_2_4_ok : rowsOk ⟨80, 225, 235, 128, 14, 11, 352, byPair 58 37 2⟩ 14 24 9 7 9 0 2 7 7 14 7 129151 6 4096 1024 10 2016 [(5, 5), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7)] [(7, 4), (6, 4), (5, 4), (4, 4), (3, 4)] l12_2_4h l12_2_4 56 64 = true := by decide +kernel
theorem l12_2_4_hard : hardAll 12 true 76 0 l12_2_4h = true := by decide +kernel
theorem l12_2_4_runs : codes true 76 0 l12_2_4 = true := by decide +kernel

def l12_3_0 : Marks := [
    ([],
      []),
    ([(4, (.rows (.rows .cell .cell) .cell))],
      []),
    ([],
      []),
    ([],
      [(3252212, 3341402256, 11)]),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [])]

def l12_3_0h : List Nat := []

theorem l12_3_0_ok : rowsOk ⟨80, 285, 431, 226, 11, 11, 412, byPair 58 37 2⟩ 4 8 9 7 14 0 2 11 0 4 11 1046528 9 4096 2016 5 2048 [(7, 0), (8, 0), (9, 0)] [(0, 32)] l12_3_0h l12_3_0 0 8 = true := by decide +kernel
theorem l12_3_0_hard : hardAll 12 true 76 0 l12_3_0h = true := by decide +kernel
theorem l12_3_0_runs : codes true 76 0 l12_3_0 = true := by decide +kernel

def l13_0_0 : Marks := [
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

def l13_0_0h : List Nat := []

theorem l13_0_0_ok : rowsOk ⟨80, 285, 431, 226, 11, 10, 413, byPair 58 37 2⟩ 4 8 9 7 14 0 2 11 0 4 11 1047552 10 8192 1 4 16 [(10, 0)] [(0, 15)] l13_0_0h l13_0_0 0 8 = true := by decide +kernel
theorem l13_0_0_hard : hardAll 12 true 77 0 l13_0_0h = true := by decide +kernel
theorem l13_0_0_runs : codes true 77 0 l13_0_0 = true := by decide +kernel

end AsIf.Lgamma
