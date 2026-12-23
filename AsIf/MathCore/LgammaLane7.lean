import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l0_2_0 : Marks := [
    ([],
      [(268303, 1079741131, 10), (494786, 1077140001, 1)])]

def l0_2_0h : List Nat := []

theorem l0_2_0_ok : rowsOk ⟨88, 550, 361, 191, 12, 23, 672, byPair 58 30 30⟩ 12 11 9 7 24 9 7 5 15 12 5 32767 0 1 131072 19 524288 [(0, 13), (0, 14), (0, 15)] [(13, 3), (14, 10), (15, 6), (13, 1)] l0_2_0h l0_2_0 0 1 = true := by decide +kernel
theorem l0_2_0_hard : hardAll 12 true 64 0 l0_2_0h = true := by decide +kernel
theorem l0_2_0_runs : codes true 64 0 l0_2_0 = true := by decide +kernel

def l0_3_0 : Marks := [
    ([],
      [(611995, 1076233833, 13), (722485, 1075526089, 9), (731934, 1075470688, 9)])]

def l0_3_0h : List Nat := []

theorem l0_3_0_ok : rowsOk ⟨88, 550, 301, 161, 10, 23, 672, byPair 58 30 30⟩ 10 11 9 7 24 9 7 6 15 10 6 32767 0 1 524288 19 1048576 [(0, 15)] [(15, 16)] l0_3_0h l0_3_0 0 1 = true := by decide +kernel
theorem l0_3_0_hard : hardAll 12 true 64 0 l0_3_0h = true := by decide +kernel
theorem l0_3_0_runs : codes true 64 0 l0_3_0 = true := by decide +kernel

def l0_4_0 : Marks := [
    ([],
      [(1488409, 1071197472, 18), (1491408, 1071180784, 18), (1715785, 1070028777, 11), (1916832, 1069135821, 5), (2016997, 1068732276, 2)])]

def l0_4_0h : List Nat := [1224904]

theorem l0_4_0_ok : rowsOk ⟨88, 550, 241, 131, 8, 23, 672, byPair 58 30 30⟩ 8 13 9 7 24 9 7 6 15 8 6 32767 0 1 1048576 20 2097152 [(0, 15)] [(15, 32)] l0_4_0h l0_4_0 0 1 = true := by decide +kernel
theorem l0_4_0_hard : hardAll 12 true 64 0 l0_4_0h = true := by decide +kernel
theorem l0_4_0_runs : codes true 64 0 l0_4_0 = true := by decide +kernel

end AsIf.Lgamma
