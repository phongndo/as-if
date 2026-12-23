import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l15_1_2 : Marks := [
    ([],
      []),
    ([],
      [(3359690, 3369738152, 18)]),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(4015011, 3370619689, 21)]),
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

def l15_1_2h : List Nat := []

theorem l15_1_2_ok : rowsOk ⟨80, 160, 235, 128, 14, 8, 291, byPair 58 37 2⟩ 14 24 9 7 9 0 2 7 4 14 7 130831 9 32768 128 7 256 [(9, 0), (9, 1), (9, 2), (9, 3), (9, 4)] [(4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] l15_1_2h l15_1_2 24 36 = true := by decide +kernel
theorem l15_1_2_hard : hardAll 12 true 79 0 l15_1_2h = true := by decide +kernel
theorem l15_1_2_runs : codes true 79 0 l15_1_2 = true := by decide +kernel

end AsIf.Lgamma
