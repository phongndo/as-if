import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l3_4_0 : Marks := [
    ([],
      [(348041, 3240131673, 5), (363241, 3240191227, 3)]),
    ([],
      [(1416431, 3242552807, 3), (1420383, 3242568045, 2)]),
    ([],
      []),
    ([],
      []),
    ([],
      [(4551658, 3248266821, 4), (4567404, 3248299696, 2)]),
    ([],
      []),
    ([],
      [(6627400, 3250972712, 6), (6677274, 3251081831, 0)]),
    ([],
      [])]

def l3_4_0h : List Nat := []

theorem l3_4_0_ok : rowsOk ⟨88, 285, 213, 117, 8, 20, 410, byPair 58 56 72⟩ 8 13 9 7 14 2 7 5 13 8 5 8191 0 8 262144 17 393216 [(0, 13)] [(13, 16)] l3_4_0h l3_4_0 0 8 = true := by decide +kernel
theorem l3_4_0_hard : hardAll 12 true 67 0 l3_4_0h = true := by decide +kernel
theorem l3_4_0_runs : codes true 67 0 l3_4_0 = true := by decide +kernel

def l3_5_0 : Marks := [
    ([],
      [(442832, 3240460690, 4)]),
    ([],
      [(1507425, 3242860764, 3)]),
    ([],
      [(2545785, 3245288784, 4)]),
    ([],
      []),
    ([],
      []),
    ([],
      [(5695326, 3249806525, 4), (5712427, 3249834212, 3)]),
    ([],
      []),
    ([],
      [])]

def l3_5_0h : List Nat := []

theorem l3_5_0_ok : rowsOk ⟨88, 285, 255, 138, 9, 20, 410, byPair 58 56 72⟩ 9 12 9 7 14 2 7 5 14 9 5 16383 0 8 393216 17 524288 [(0, 14)] [(14, 8)] l3_5_0h l3_5_0 0 8 = true := by decide +kernel
theorem l3_5_0_hard : hardAll 12 true 67 0 l3_5_0h = true := by decide +kernel
theorem l3_5_0_runs : codes true 67 0 l3_5_0 = true := by decide +kernel

def l3_6_0 : Marks := [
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
      [(5821570, 3249978328, 4)]),
    ([],
      []),
    ([],
      [(7884596, 3252779643, 6)])]

def l3_6_0h : List Nat := [5826654]

theorem l3_6_0_ok : rowsOk ⟨88, 285, 255, 138, 9, 20, 410, byPair 58 56 72⟩ 9 12 9 7 14 2 7 5 14 9 5 16383 0 8 524288 17 655360 [(0, 14)] [(14, 8)] l3_6_0h l3_6_0 0 8 = true := by decide +kernel
theorem l3_6_0_hard : hardAll 12 true 67 0 l3_6_0h = true := by decide +kernel
theorem l3_6_0_runs : codes true 67 0 l3_6_0 = true := by decide +kernel

def l3_7_0 : Marks := [
    ([],
      []),
    ([],
      []),
    ([],
      [(2758675, 3245735829, 15), (2789307, 3245762327, 11), (2829282, 3245779479, 6)]),
    ([],
      [(3874361, 3247374367, 7)]),
    ([],
      []),
    ([],
      [(5963020, 3250076614, 8)]),
    ([],
      [(6963132, 3251462561, 14)]),
    ([],
      [])]

def l3_7_0h : List Nat := []

theorem l3_7_0_ok : rowsOk ⟨88, 285, 213, 117, 8, 20, 410, byPair 58 56 72⟩ 8 13 9 7 14 2 7 5 13 8 5 8191 0 8 655360 17 786432 [(0, 13)] [(13, 16)] l3_7_0h l3_7_0 0 8 = true := by decide +kernel
theorem l3_7_0_hard : hardAll 12 true 67 0 l3_7_0h = true := by decide +kernel
theorem l3_7_0_runs : codes true 67 0 l3_7_0 = true := by decide +kernel

end AsIf.Lgamma
