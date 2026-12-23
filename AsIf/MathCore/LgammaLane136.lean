import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l11_1_0 : Marks := [
    ([],
      []),
    ([],
      [(177640, 3327735664, 3)]),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(787738, 3328907057, 3)]),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(1435198, 3330161472, 2)]),
    ([],
      [(1533111, 3330314655, 4)])]

def l11_1_0h : List Nat := []

theorem l11_1_0_ok : rowsOk ⟨80, 250, 239, 130, 14, 12, 376, byPair 58 38 2⟩ 14 24 9 7 9 0 2 7 8 14 7 127231 5 2048 32 11 2048 [(5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8)] [(3, 3), (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (3, 1)] l11_1_0h l11_1_0 0 12 = true := by decide +kernel
theorem l11_1_0_hard : hardAll 12 true 75 0 l11_1_0h = true := by decide +kernel
theorem l11_1_0_runs : codes true 75 0 l11_1_0 = true := by decide +kernel

end AsIf.Lgamma
