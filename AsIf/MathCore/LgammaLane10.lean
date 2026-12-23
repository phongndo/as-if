import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l0_11_0 : Marks := [
    ([],
      [(8021085, 1075746299, 15), (8109097, 1076848944, 11)])]

def l0_11_0h : List Nat := []

theorem l0_11_0_ok : rowsOk ⟨88, 550, 361, 191, 12, 23, 672, byPair 58 30 30⟩ 12 11 9 7 24 9 7 6 15 12 6 32767 0 1 7864320 19 8257536 [(0, 13), (0, 14), (0, 15)] [(15, 6), (14, 10), (13, 4)] l0_11_0h l0_11_0 0 1 = true := by decide +kernel
theorem l0_11_0_hard : hardAll 12 true 64 0 l0_11_0h = true := by decide +kernel
theorem l0_11_0_runs : codes true 64 0 l0_11_0 = true := by decide +kernel

end AsIf.Lgamma
