import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l17_0_2 : Marks := [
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
      [(6364629, 3391072864, 10)]),
    ([],
      []),
    ([],
      [(6838610, 3391439131, 13), (6946893, 3391522937, 18)])]

def l17_0_2h : List Nat := []

theorem l17_0_2_ok : rowsOk ⟨80, 187, 283, 152, 8, 6, 320, byPair 58 35 2⟩ 4 24 9 7 10 0 1 8 0 4 8 262080 12 131072 1 5 32 [(11, 0), (12, 0)] [(0, 31)] l17_0_2h l17_0_2 18 27 = true := by decide +kernel
theorem l17_0_2_hard : hardAll 12 true 81 0 l17_0_2h = true := by decide +kernel
theorem l17_0_2_runs : codes true 81 0 l17_0_2 = true := by decide +kernel

def l17_0_3 : Marks := [
    ([],
      []),
    ([],
      [(7400467, 3391874499, 12), (7491801, 3391945390, 6)]),
    ([],
      []),
    ([],
      []),
    ([],
      [])]

def l17_0_3h : List Nat := []

theorem l17_0_3_ok : rowsOk ⟨80, 187, 283, 152, 8, 6, 320, byPair 58 35 2⟩ 4 24 9 7 10 0 1 8 0 4 8 262080 12 131072 1 5 32 [(11, 0), (12, 0)] [(0, 31)] l17_0_3h l17_0_3 27 32 = true := by decide +kernel
theorem l17_0_3_hard : hardAll 12 true 81 0 l17_0_3h = true := by decide +kernel
theorem l17_0_3_runs : codes true 81 0 l17_0_3 = true := by decide +kernel

end AsIf.Lgamma
