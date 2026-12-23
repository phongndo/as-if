import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l2_9_0 : Marks := [
    ([],
      []),
    ([],
      [(3973923, 3229849152, 24)]),
    ([],
      [(6043808, 3234078289, 27)]),
    ([],
      [])]

def l2_9_0h : List Nat := []

theorem l2_9_0_ok : rowsOk ⟨88, 360, 283, 152, 10, 21, 484, byPair 58 18 66⟩ 10 14 9 7 17 6 7 5 14 10 5 16383 0 4 1835008 18 2031616 [(0, 12), (0, 13), (0, 14)] [(14, 2), (13, 14), (12, 12)] l2_9_0h l2_9_0 0 4 = true := by decide +kernel
theorem l2_9_0_hard : hardAll 12 true 66 0 l2_9_0h = true := by decide +kernel
theorem l2_9_0_runs : codes true 66 0 l2_9_0 = true := by decide +kernel

end AsIf.Lgamma
