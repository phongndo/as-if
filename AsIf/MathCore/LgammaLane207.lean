import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l18_0_2 : Marks := [
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(7273473, 3400843085, 14)]),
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
      []),
    ([],
      []),
    ([],
      [])]

def l18_0_2h : List Nat := []

theorem l18_0_2_ok : rowsOk ⟨80, 160, 235, 128, 7, 5, 294, byPair 58 35 2⟩ 4 23 9 7 9 0 1 7 0 4 7 131040 12 262144 1 4 16 [(12, 0)] [(0, 15)] l18_0_2h l18_0_2 52 64 = true := by decide +kernel
theorem l18_0_2_hard : hardAll 12 true 82 0 l18_0_2h = true := by decide +kernel
theorem l18_0_2_runs : codes true 82 0 l18_0_2 = true := by decide +kernel

def l18_1_0 : Marks := [
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(466901, 3393372952, 10)]),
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
      []),
    ([],
      []),
    ([],
      [(1533276, 3395050988, 3), (1551800, 3395080272, 7)]),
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
      []),
    ([],
      [(3105618, 3397468616, 13)]),
    ([],
      [])]

def l18_1_0h : List Nat := []

theorem l18_1_0_ok : rowsOk ⟨80, 160, 235, 128, 7, 5, 294, byPair 58 35 2⟩ 4 24 9 7 9 0 1 7 0 4 7 131040 12 262144 16 4 32 [(12, 0)] [(0, 16)] l18_1_0h l18_1_0 0 25 = true := by decide +kernel
theorem l18_1_0_hard : hardAll 12 true 82 0 l18_1_0h = true := by decide +kernel
theorem l18_1_0_runs : codes true 82 0 l18_1_0 = true := by decide +kernel

end AsIf.Lgamma
