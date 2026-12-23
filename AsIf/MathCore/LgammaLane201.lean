import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l17_0_0 : Marks := [
    ([],
      []),
    ([(18, (.rows .cell .cell))],
      [(503759, 3384271639, 16)]),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(1650629, 3385978132, 26)]),
    ([],
      [(1928068, 3386393485, 27)]),
    ([(30, (.rows .cell .cell))],
      [(2264010, 3386897677, 21)])]

def l17_0_0h : List Nat := []

theorem l17_0_0_ok : rowsOk ⟨80, 187, 283, 152, 8, 6, 320, byPair 58 35 2⟩ 4 24 9 7 10 0 1 8 0 4 8 262080 12 131072 1 5 32 [(11, 0), (12, 0)] [(0, 31)] l17_0_0h l17_0_0 0 9 = true := by decide +kernel
theorem l17_0_0_hard : hardAll 12 true 81 0 l17_0_0h = true := by decide +kernel
theorem l17_0_0_runs : codes true 81 0 l17_0_0 = true := by decide +kernel

def l17_0_1 : Marks := [
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(3393354, 3388602092, 21)]),
    ([(29, (.rows .cell .cell))],
      [(3581634, 3388887587, 29)]),
    ([(4, (.rows .cell .cell)), (8, (.rows .cell .cell))],
      []),
    ([],
      [(4164738, 3389385878, 29)]),
    ([],
      []),
    ([],
      [])]

def l17_0_1h : List Nat := []

theorem l17_0_1_ok : rowsOk ⟨80, 187, 283, 152, 8, 6, 320, byPair 58 35 2⟩ 4 24 9 7 10 0 1 8 0 4 8 262080 12 131072 1 5 32 [(11, 0), (12, 0)] [(0, 31)] l17_0_1h l17_0_1 9 18 = true := by decide +kernel
theorem l17_0_1_hard : hardAll 12 true 81 0 l17_0_1h = true := by decide +kernel
theorem l17_0_1_runs : codes true 81 0 l17_0_1 = true := by decide +kernel

end AsIf.Lgamma
