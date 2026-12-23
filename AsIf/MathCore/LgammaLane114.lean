import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l9_1_1 : Marks := [
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(1954603, 3310821238, 4)]),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(2365127, 3311485507, 3)]),
    ([],
      [(2546650, 3311780643, 2)]),
    ([],
      []),
    ([],
      [(2774452, 3312151188, 3)])]

def l9_1_1h : List Nat := []

theorem l9_1_1_ok : rowsOk ⟨80, 300, 251, 136, 12, 14, 424, byPair 58 39 2⟩ 12 24 9 7 9 0 2 7 10 12 7 115711 3 512 64 13 8192 [(2, 10), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10)] [(3, 1), (4, 5), (5, 5), (6, 5), (7, 5), (8, 5), (9, 5), (10, 3), (3, 1)] l9_1_1h l9_1_1 11 22 = true := by decide +kernel
theorem l9_1_1_hard : hardAll 12 true 73 0 l9_1_1h = true := by decide +kernel
theorem l9_1_1_runs : codes true 73 0 l9_1_1 = true := by decide +kernel

end AsIf.Lgamma
