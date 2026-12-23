import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l2_3_0b : Marks := [
    ([],
      [(2399514, 3225689063, 15), (2405371, 3225784134, 14), (2463565, 3226648788, 10)]),
    ([],
      []),
    ([],
      [(6571540, 3235387076, 17), (6642982, 3235973017, 11)])]

def l2_3_0bh : List Nat := [2434349]

theorem l2_3_0b_ok : rowsOk ⟨88, 360, 255, 138, 9, 21, 484, byPair 58 18 66⟩ 9 13 9 7 17 6 7 5 14 9 5 16383 0 4 262144 18 524288 [(0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(13, 7), (14, 12), (13, 1)] l2_3_0bh l2_3_0b 1 4 = true := by decide +kernel
theorem l2_3_0b_hard : hardAll 12 true 66 0 l2_3_0bh = true := by decide +kernel
theorem l2_3_0b_runs : codes true 66 0 l2_3_0b = true := by decide +kernel

def l2_4_0 : Marks := [
    ([],
      []),
    ([],
      [(2672573, 3228951553, 12), (2702308, 3229209129, 11), (2767535, 3229671438, 7), (2829534, 3229892521, 3)]),
    ([],
      [(4738147, 3232984528, 14), (4914738, 3233726093, 4)]),
    ([],
      [(6842419, 3237177149, 14)])]

def l2_4_0h : List Nat := []

theorem l2_4_0_ok : rowsOk ⟨88, 360, 227, 124, 8, 21, 484, byPair 58 18 66⟩ 8 13 9 7 17 6 7 5 14 8 5 16383 0 4 524288 18 786432 [(0, 14)] [(14, 16)] l2_4_0h l2_4_0 0 4 = true := by decide +kernel
theorem l2_4_0_hard : hardAll 12 true 66 0 l2_4_0h = true := by decide +kernel
theorem l2_4_0_runs : codes true 66 0 l2_4_0 = true := by decide +kernel

end AsIf.Lgamma
