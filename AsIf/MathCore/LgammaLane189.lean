import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l15_1_4 : Marks := [
    ([],
      [(6307320, 3372978145, 7)]),
    ([],
      [(6482909, 3373098488, 16)]),
    ([],
      []),
    ([],
      []),
    ([],
      [(6892217, 3373379473, 20)]),
    ([],
      []),
    ([],
      [(7208166, 3373596816, 14)]),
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

def l15_1_4h : List Nat := []

theorem l15_1_4_ok : rowsOk ⟨80, 160, 235, 128, 14, 8, 291, byPair 58 37 2⟩ 14 24 9 7 9 0 2 7 4 14 7 130831 9 32768 128 7 256 [(9, 0), (9, 1), (9, 2), (9, 3), (9, 4)] [(4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] l15_1_4h l15_1_4 48 60 = true := by decide +kernel
theorem l15_1_4_hard : hardAll 12 true 79 0 l15_1_4h = true := by decide +kernel
theorem l15_1_4_runs : codes true 79 0 l15_1_4 = true := by decide +kernel

end AsIf.Lgamma
