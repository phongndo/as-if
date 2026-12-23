import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l17_1_2 : Marks := [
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
      [(6573182, 3391233899, 1), (6584816, 3391242896, 15)]),
    ([],
      [(6735655, 3391359495, 24)]),
    ([(15, (.rows (.rows (.rows .cell .cell) .cell) .cell))],
      [(6889343, 3391478379, 0)]),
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
      [(7690598, 3392099805, 25)]),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(8192559, 3392490380, 16)]),
    ([],
      [])]

def l17_1_2h : List Nat := []

theorem l17_1_2_ok : rowsOk ⟨80, 160, 235, 128, 7, 6, 293, byPair 58 35 2⟩ 4 24 9 7 9 0 1 7 0 4 7 131008 11 131072 32 5 64 [(8, 0), (9, 0), (10, 0), (11, 0)] [(0, 32)] l17_1_2h l17_1_2 44 64 = true := by decide +kernel
theorem l17_1_2_hard : hardAll 12 true 81 0 l17_1_2h = true := by decide +kernel
theorem l17_1_2_runs : codes true 81 0 l17_1_2 = true := by decide +kernel

end AsIf.Lgamma
