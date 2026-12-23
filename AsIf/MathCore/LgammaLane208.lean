import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l18_1_1 : Marks := [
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
      []),
    ([],
      [(4856219, 3398876116, 4)]),
    ([],
      [(4994553, 3398987983, 6)]),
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
      [(6180400, 3399950507, 15)]),
    ([],
      []),
    ([],
      [])]

def l18_1_1h : List Nat := []

theorem l18_1_1_ok : rowsOk ⟨80, 160, 235, 128, 7, 5, 294, byPair 58 35 2⟩ 4 24 9 7 9 0 1 7 0 4 7 131040 12 262144 16 4 32 [(12, 0)] [(0, 16)] l18_1_1h l18_1_1 25 50 = true := by decide +kernel
theorem l18_1_1_hard : hardAll 12 true 82 0 l18_1_1h = true := by decide +kernel
theorem l18_1_1_runs : codes true 82 0 l18_1_1 = true := by decide +kernel

def l18_1_2 : Marks := [
    ([],
      []),
    ([],
      []),
    ([],
      [(6818416, 3400470899, 15)]),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(7381842, 3400931846, 13)]),
    ([],
      []),
    ([],
      [(7675475, 3401172574, 12)]),
    ([],
      []),
    ([],
      [(7964475, 3401409828, 4)]),
    ([],
      []),
    ([],
      [(8164892, 3401574549, 3)]),
    ([],
      [])]

def l18_1_2h : List Nat := []

theorem l18_1_2_ok : rowsOk ⟨80, 160, 235, 128, 7, 5, 294, byPair 58 35 2⟩ 4 24 9 7 9 0 1 7 0 4 7 131040 12 262144 16 4 32 [(12, 0)] [(0, 16)] l18_1_2h l18_1_2 50 64 = true := by decide +kernel
theorem l18_1_2_hard : hardAll 12 true 82 0 l18_1_2h = true := by decide +kernel
theorem l18_1_2_runs : codes true 82 0 l18_1_2 = true := by decide +kernel

end AsIf.Lgamma
