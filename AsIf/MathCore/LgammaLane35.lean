import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l3_2_0 : Marks := [
    ([],
      [(60135, 3237716526, 15)]),
    ([],
      []),
    ([],
      [(2176727, 3242925938, 11)]),
    ([],
      [(3204144, 3245076186, 16)]),
    ([],
      [(4309978, 3247461810, 2)]),
    ([],
      []),
    ([],
      []),
    ([],
      [])]

def l3_2_0h : List Nat := []

theorem l3_2_0_ok : rowsOk ⟨88, 285, 265, 143, 10, 20, 410, byPair 58 56 72⟩ 10 14 9 7 14 2 7 5 13 10 5 8191 0 8 32768 17 131072 [(0, 11), (0, 12), (0, 13)] [(11, 11), (12, 14), (13, 2), (11, 1)] l3_2_0h l3_2_0 0 8 = true := by decide +kernel
theorem l3_2_0_hard : hardAll 12 true 67 0 l3_2_0h = true := by decide +kernel
theorem l3_2_0_runs : codes true 67 0 l3_2_0 = true := by decide +kernel

def l3_3_0 : Marks := [
    ([],
      [(148329, 3238967055, 13), (181278, 3239231209, 9)]),
    ([],
      [(1218391, 3241467043, 11), (1256646, 3241743753, 6)]),
    ([],
      []),
    ([],
      [(3316076, 3246411813, 11)]),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(7551804, 3252046509, 6)])]

def l3_3_0h : List Nat := []

theorem l3_3_0_ok : rowsOk ⟨88, 285, 265, 143, 10, 20, 410, byPair 58 56 72⟩ 10 13 9 7 14 2 7 5 13 10 5 8191 0 8 131072 17 262144 [(0, 13)] [(13, 16)] l3_3_0h l3_3_0 0 8 = true := by decide +kernel
theorem l3_3_0_hard : hardAll 12 true 67 0 l3_3_0h = true := by decide +kernel
theorem l3_3_0_runs : codes true 67 0 l3_3_0 = true := by decide +kernel

end AsIf.Lgamma
