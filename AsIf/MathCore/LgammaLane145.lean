import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l11_2_3 : Marks := [
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(5697275, 3334466698, 8)]),
    ([],
      []),
    ([],
      [(5909511, 3334683575, 15), (5958585, 3334733657, 16), (5969997, 3334745451, 19)]),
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
      [])]

def l11_2_3h : List Nat := []

theorem l11_2_3_ok : rowsOk ⟨80, 250, 239, 130, 14, 12, 376, byPair 58 38 2⟩ 14 24 9 7 9 0 2 7 8 14 7 127231 5 2048 2048 11 4032 [(4, 6), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8)] [(8, 4), (7, 4), (6, 4), (5, 4), (4, 4)] l11_2_3h l11_2_3 39 52 = true := by decide +kernel
theorem l11_2_3_hard : hardAll 12 true 75 0 l11_2_3h = true := by decide +kernel
theorem l11_2_3_runs : codes true 75 0 l11_2_3 = true := by decide +kernel

end AsIf.Lgamma
