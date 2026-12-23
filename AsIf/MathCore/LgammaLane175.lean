import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l14_1_1 : Marks := [
    ([],
      [(1629156, 3358176435, 16)]),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(2336559, 3359053378, 31)]),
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

def l14_1_1h : List Nat := []

theorem l14_1_1_ok : rowsOk ⟨80, 175, 235, 128, 12, 9, 305, byPair 58 37 2⟩ 12 24 9 7 9 0 2 7 5 12 7 130591 8 16384 256 8 512 [(4, 5), (5, 5), (6, 5), (7, 5), (8, 0), (8, 1), (8, 2), (8, 3), (8, 4), (8, 5)] [(5, 3), (4, 5), (3, 5), (2, 5), (1, 5), (0, 10)] l14_1_1h l14_1_1 12 24 = true := by decide +kernel
theorem l14_1_1_hard : hardAll 12 true 78 0 l14_1_1h = true := by decide +kernel
theorem l14_1_1_runs : codes true 78 0 l14_1_1 = true := by decide +kernel

end AsIf.Lgamma
