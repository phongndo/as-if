import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l9_2_3 : Marks := [
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(5324149, 3314935093, 12)]),
    ([],
      []),
    ([],
      []),
    ([],
      [(5650148, 3315212385, 21)]),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [])]

def l9_2_3h : List Nat := []

theorem l9_2_3_ok : rowsOk ⟨80, 300, 251, 136, 12, 14, 424, byPair 58 39 2⟩ 12 24 9 7 9 0 2 7 10 12 7 115711 3 512 8192 13 16256 [(3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10)] [(10, 3), (9, 5), (8, 5), (7, 5), (6, 5), (5, 5), (4, 2)] l9_2_3h l9_2_3 36 48 = true := by decide +kernel
theorem l9_2_3_hard : hardAll 12 true 73 0 l9_2_3h = true := by decide +kernel
theorem l9_2_3_runs : codes true 73 0 l9_2_3 = true := by decide +kernel

end AsIf.Lgamma
