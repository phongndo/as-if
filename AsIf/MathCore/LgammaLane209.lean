import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l19_0_0 : Marks := [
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
      []),
    ([],
      []),
    ([],
      [(1192820, 3403732381, 3)]),
    ([],
      [(1318483, 3403941442, 4)]),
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
    ([(6, (.rows (.rows .cell (.rows .cell (.rows .cell (.rows .cell .cell)))) .cell)),
      (7, (.rows (.rows .cell (.rows .cell (.rows .cell (.rows .cell .cell)))) .cell))],
      [(2453060, 3405806372, 3)]),
    ([],
      []),
    ([],
      []),
    ([],
      [(2861239, 3406149369, 0)]),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(3364402, 3406573450, 5)]),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [])]

def l19_0_0h : List Nat := []

theorem l19_0_0_ok : rowsOk ⟨80, 160, 235, 128, 7, 4, 295, byPair 58 35 2⟩ 4 23 9 7 9 0 1 7 0 4 7 131056 13 524288 1 3 8 [(8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (13, 0)] [(0, 7)] l19_0_0h l19_0_0 0 30 = true := by decide +kernel
theorem l19_0_0_hard : hardAll 12 true 83 0 l19_0_0h = true := by decide +kernel
theorem l19_0_0_runs : codes true 83 0 l19_0_0 = true := by decide +kernel

def l19_0_1 : Marks := [
    ([],
      [(4000966, 3407111890, 1)]),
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
      [(5689409, 3408549705, 6)]),
    ([],
      [(5788259, 3408634291, 4)]),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(6468370, 3409217407, 5)]),
    ([],
      [(6562194, 3409298005, 5)]),
    ([],
      [(6707892, 3409423238, 3)]),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(7425911, 3410041668, 0)]),
    ([],
      []),
    ([],
      []),
    ([],
      [])]

def l19_0_1h : List Nat := []

theorem l19_0_1_ok : rowsOk ⟨80, 160, 235, 128, 7, 4, 295, byPair 58 35 2⟩ 4 23 9 7 9 0 1 7 0 4 7 131056 13 524288 1 3 8 [(8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (13, 0)] [(0, 7)] l19_0_1h l19_0_1 30 60 = true := by decide +kernel
theorem l19_0_1_hard : hardAll 12 true 83 0 l19_0_1h = true := by decide +kernel
theorem l19_0_1_runs : codes true 83 0 l19_0_1 = true := by decide +kernel

def l19_0_2 : Marks := [
    ([],
      [(7967958, 3410509888, 1)]),
    ([],
      []),
    ([],
      []),
    ([],
      [])]

def l19_0_2h : List Nat := []

theorem l19_0_2_ok : rowsOk ⟨80, 160, 235, 128, 7, 4, 295, byPair 58 35 2⟩ 4 23 9 7 9 0 1 7 0 4 7 131056 13 524288 1 3 8 [(8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (13, 0)] [(0, 7)] l19_0_2h l19_0_2 60 64 = true := by decide +kernel
theorem l19_0_2_hard : hardAll 12 true 83 0 l19_0_2h = true := by decide +kernel
theorem l19_0_2_runs : codes true 83 0 l19_0_2 = true := by decide +kernel

end AsIf.Lgamma
