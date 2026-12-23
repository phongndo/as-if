import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l2_5_0 : Marks := [
    ([],
      []),
    ([],
      [(3103236, 3230619689, 1)]),
    ([],
      [(4993475, 3233992195, 7)]),
    ([],
      [])]

def l2_5_0h : List Nat := []

theorem l2_5_0_ok : rowsOk ⟨88, 360, 271, 146, 9, 21, 484, byPair 58 18 66⟩ 9 12 9 7 17 6 7 6 15 9 6 32767 0 4 786432 18 1048576 [(0, 15)] [(15, 8)] l2_5_0h l2_5_0 0 4 = true := by decide +kernel
theorem l2_5_0_hard : hardAll 12 true 66 0 l2_5_0h = true := by decide +kernel
theorem l2_5_0_runs : codes true 66 0 l2_5_0 = true := by decide +kernel

end AsIf.Lgamma
