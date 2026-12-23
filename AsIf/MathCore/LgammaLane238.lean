import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l22_0_1 : Marks := [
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
      []),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [])]

def l22_0_1h : List Nat := []

theorem l22_0_1_ok : rowsOk ⟨80, 112, 151, 86, 5, 1, 250, byPair 58 35 2⟩ 4 24 9 7 7 0 1 5 0 4 5 32766 14 4194304 1 0 2 [(14, 0)] [(0, 1)] l22_0_1h l22_0_1 221 256 = true := by decide +kernel
theorem l22_0_1_hard : hardAll 12 true 86 0 l22_0_1h = true := by decide +kernel
theorem l22_0_1_runs : codes true 86 0 l22_0_1 = true := by decide +kernel

end AsIf.Lgamma
