import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l15_1_3 : Marks := [
    ([],
      []),
    ([],
      [(4910772, 3371831604, 20)]),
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
      [(5667555, 3372540892, 15)]),
    ([],
      [(5876966, 3372683825, 14)]),
    ([],
      [(5919686, 3372713018, 19)]),
    ([],
      []),
    ([],
      [(6181628, 3372892085, 3)])]

def l15_1_3h : List Nat := []

theorem l15_1_3_ok : rowsOk ⟨80, 160, 235, 128, 14, 8, 291, byPair 58 37 2⟩ 14 24 9 7 9 0 2 7 4 14 7 130831 9 32768 128 7 256 [(9, 0), (9, 1), (9, 2), (9, 3), (9, 4)] [(4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] l15_1_3h l15_1_3 36 48 = true := by decide +kernel
theorem l15_1_3_hard : hardAll 12 true 79 0 l15_1_3h = true := by decide +kernel
theorem l15_1_3_runs : codes true 79 0 l15_1_3 = true := by decide +kernel

end AsIf.Lgamma
