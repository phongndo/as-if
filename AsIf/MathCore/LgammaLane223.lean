import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l5_2_4a : Marks := [
    ([],
      [(5495603, 3273448492, 21)]),
    ([],
      [(5656389, 3273749794, 38)])]

def l5_2_4ah : List Nat := [5753267]

theorem l5_2_4a_ok : rowsOk ⟨80, 400, 339, 180, 12, 18, 519, byPair 58 45 2⟩ 12 24 9 7 10 0 4 5 14 12 5 16383 0 32 131072 17 261632 [(0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(14, 3), (13, 5), (12, 5), (11, 5), (10, 5), (9, 5), (8, 5), (7, 5), (6, 2)] l5_2_4ah l5_2_4a 20 22 = true := by decide +kernel
theorem l5_2_4a_hard : hardAll 12 true 69 0 l5_2_4ah = true := by decide +kernel
theorem l5_2_4a_runs : codes true 69 0 l5_2_4a = true := by decide +kernel

end AsIf.Lgamma
