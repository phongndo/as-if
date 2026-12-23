import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l16_0_3 : Marks := [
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
      [(6340774, 3382027764, 4)]),
    ([],
      []),
    ([],
      []),
    ([],
      [(6777908, 3382346547, 2)]),
    ([],
      [(6903994, 3382438643, 1)]),
    ([],
      []),
    ([],
      []),
    ([],
      [])]

def l16_0_3h : List Nat := []

theorem l16_0_3_ok : rowsOk ⟨80, 160, 235, 128, 14, 7, 292, byPair 58 35 2⟩ 14 24 9 7 9 0 1 7 3 14 7 130951 10 65536 1 6 64 [(7, 0), (7, 3), (8, 0), (8, 3), (9, 0), (9, 3), (10, 0), (10, 1), (10, 2), (10, 3)] [(0, 6), (1, 4), (2, 4), (3, 4), (0, 1)] l16_0_3h l16_0_3 42 56 = true := by decide +kernel
theorem l16_0_3_hard : hardAll 12 true 80 0 l16_0_3h = true := by decide +kernel
theorem l16_0_3_runs : codes true 80 0 l16_0_3 = true := by decide +kernel

end AsIf.Lgamma
