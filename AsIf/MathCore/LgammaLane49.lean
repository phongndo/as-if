import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l4_11_0 : Marks := [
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
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [])]

def l4_11_0h : List Nat := []

theorem l4_11_0_ok : rowsOk ⟨80, 234, 109, 65, 14, 19, 352, byPair 58 50 2⟩ 14 5 9 7 12 0 7 3 3 14 3 7 0 16 524160 7 524288 [(0, 0), (0, 1), (0, 2), (0, 3)] [(3, 8), (2, 8), (1, 8), (0, 16)] l4_11_0h l4_11_0 0 16 = true := by decide +kernel
theorem l4_11_0_hard : hardAll 12 true 68 0 l4_11_0h = true := by decide +kernel
theorem l4_11_0_runs : codes true 68 0 l4_11_0 = true := by decide +kernel

end AsIf.Lgamma
