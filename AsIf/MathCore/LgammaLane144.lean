import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l11_2_2 : Marks := [
    ([],
      []),
    ([],
      [(3545987, 3332299298, 16), (3578591, 3332331862, 17), (3600102, 3332352619, 8), (3627969, 3332381061, 16), (3653097, 3332405827, 12)]),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(4098924, 3332852254, 16)]),
    ([],
      [(4295714, 3333049728, 15)]),
    ([],
      [(4406299, 3333160905, 15)]),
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

def l11_2_2h : List Nat := []

theorem l11_2_2_ok : rowsOk ⟨80, 250, 239, 130, 14, 12, 376, byPair 58 38 2⟩ 14 24 9 7 9 0 2 7 8 14 7 127231 5 2048 2048 11 4032 [(4, 6), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8)] [(8, 4), (7, 4), (6, 4), (5, 4), (4, 4)] l11_2_2h l11_2_2 26 39 = true := by decide +kernel
theorem l11_2_2_hard : hardAll 12 true 75 0 l11_2_2h = true := by decide +kernel
theorem l11_2_2_runs : codes true 75 0 l11_2_2 = true := by decide +kernel

end AsIf.Lgamma
