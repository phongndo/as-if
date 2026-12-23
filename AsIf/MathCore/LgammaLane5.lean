import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def lh_9_0 : Marks := [
    ([],
      [])]

def lh_9_0h : List Nat := []

theorem lh_9_0_ok : rowsOk ⟨88, 805, 161, 91, 14, 24, 926, byPair 58 30 1⟩ 14 4 9 7 34 9 7 3 5 14 3 31 0 0 16776704 9 16777216 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5)] [(5, 8), (4, 8), (3, 8), (2, 8), (1, 8), (0, 16)] lh_9_0h lh_9_0 0 1 = true := by decide +kernel
theorem lh_9_0_hard : hardAll 12 true 63 8388608 lh_9_0h = true := by decide +kernel
theorem lh_9_0_runs : codes true 63 8388608 lh_9_0 = true := by decide +kernel

def l0_0_0 : Marks := [
    ([],
      [])]

def l0_0_0h : List Nat := []

theorem l0_0_0_ok : rowsOk ⟨88, 550, 135, 78, 14, 23, 672, byPair 58 30 30⟩ 14 4 9 7 24 9 7 3 4 14 3 15 0 1 1 8 256 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)] [(0, 14), (1, 8), (2, 8), (3, 8), (4, 8), (0, 1)] l0_0_0h l0_0_0 0 1 = true := by decide +kernel
theorem l0_0_0_hard : hardAll 12 true 64 0 l0_0_0h = true := by decide +kernel
theorem l0_0_0_runs : codes true 64 0 l0_0_0 = true := by decide +kernel

end AsIf.Lgamma
