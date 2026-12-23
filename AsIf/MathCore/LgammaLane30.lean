import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l2_6_0 : Marks := [
    ([],
      [(1066358, 3224691632, 7), (1157415, 3224931617, 4), (1234684, 3225073580, 2), (1239325, 3225080242, 2), (1249214, 3225093715, 1),
      (1266218, 3225114561, 1)]),
    ([],
      []),
    ([],
      [(5303905, 3234735658, 6), (5357768, 3234818400, 4)]),
    ([],
      [(7341860, 3238428774, 7), (7441962, 3238520771, 4), (7474877, 3238545851, 3)])]

def l2_6_0h : List Nat := []

theorem l2_6_0_ok : rowsOk ⟨88, 360, 271, 146, 9, 21, 484, byPair 58 18 66⟩ 9 12 9 7 17 6 7 6 15 9 6 32767 0 4 1048576 18 1310720 [(0, 15)] [(15, 8)] l2_6_0h l2_6_0 0 4 = true := by decide +kernel
theorem l2_6_0_hard : hardAll 12 true 66 0 l2_6_0h = true := by decide +kernel
theorem l2_6_0_runs : codes true 66 0 l2_6_0 = true := by decide +kernel

def l2_7_0 : Marks := [
    ([],
      [(1364855, 3225174801, 12), (1510718, 3225047465, 3), (1566276, 3224916342, 0)]),
    ([],
      []),
    ([],
      []),
    ([],
      [])]

def l2_7_0h : List Nat := []

theorem l2_7_0_ok : rowsOk ⟨88, 360, 227, 124, 8, 21, 484, byPair 58 18 66⟩ 8 13 9 7 17 6 7 5 14 8 5 16383 0 4 1310720 18 1572864 [(0, 14)] [(14, 16)] l2_7_0h l2_7_0 0 4 = true := by decide +kernel
theorem l2_7_0_hard : hardAll 12 true 66 0 l2_7_0h = true := by decide +kernel
theorem l2_7_0_runs : codes true 66 0 l2_7_0 = true := by decide +kernel

def l2_8_0 : Marks := [
    ([],
      [(1648968, 3224612999, 15), (1655158, 3224584213, 14), (1749654, 3224011105, 9)]),
    ([],
      [(3807635, 3230640132, 11)]),
    ([],
      []),
    ([],
      [(8113065, 3238281833, 1)])]

def l2_8_0h : List Nat := []

theorem l2_8_0_ok : rowsOk ⟨88, 360, 255, 138, 9, 21, 484, byPair 58 18 66⟩ 9 13 9 7 17 6 7 5 14 9 5 16383 0 4 1572864 18 1835008 [(0, 13), (0, 14)] [(14, 12), (13, 8)] l2_8_0h l2_8_0 0 4 = true := by decide +kernel
theorem l2_8_0_hard : hardAll 12 true 66 0 l2_8_0h = true := by decide +kernel
theorem l2_8_0_runs : codes true 66 0 l2_8_0 = true := by decide +kernel

end AsIf.Lgamma
