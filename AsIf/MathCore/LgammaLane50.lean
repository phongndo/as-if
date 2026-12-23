import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l2_2_0b : Marks := [
    ([],
      [(2163885, 3216129991, 27), (2198989, 3219897635, 19)]),
    ([],
      [(4266735, 3226578915, 26), (4305671, 3228518409, 16)]),
    ([],
      [(6376374, 3232544934, 23)])]

def l2_2_0bh : List Nat := []

theorem l2_2_0b_ok : rowsOk ⟨88, 360, 283, 152, 10, 21, 484, byPair 58 18 66⟩ 10 14 9 7 17 6 7 5 14 10 5 16383 0 4 65536 18 262144 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(12, 11), (13, 14), (14, 2), (12, 1)] l2_2_0bh l2_2_0b 1 4 = true := by decide +kernel
theorem l2_2_0b_hard : hardAll 12 true 66 0 l2_2_0bh = true := by decide +kernel
theorem l2_2_0b_runs : codes true 66 0 l2_2_0b = true := by decide +kernel

end AsIf.Lgamma
