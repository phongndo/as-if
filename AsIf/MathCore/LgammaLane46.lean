import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l4_9_0 : Marks := [
    ([],
      [(460297, 3254270411, 19)]),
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
      [(5196775, 3261734528, 15)]),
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

def l4_9_0h : List Nat := []

theorem l4_9_0_ok : rowsOk ⟨80, 234, 295, 158, 12, 19, 352, byPair 58 50 2⟩ 12 14 9 7 12 0 7 5 12 12 5 4095 0 16 458752 16 507904 [(0, 10), (0, 11), (0, 12)] [(12, 6), (11, 10), (10, 4)] l4_9_0h l4_9_0 0 16 = true := by decide +kernel
theorem l4_9_0_hard : hardAll 12 true 68 0 l4_9_0h = true := by decide +kernel
theorem l4_9_0_runs : codes true 68 0 l4_9_0 = true := by decide +kernel

end AsIf.Lgamma
