import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l13_1_4 : Marks := [
    ([],
      []),
    ([],
      [(7533912, 3355664754, 3)]),
    ([],
      []),
    ([],
      [(7753920, 3355797537, 6), (7828891, 3355842872, 2)]),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [])]

def l13_1_4h : List Nat := []

theorem l13_1_4_ok : rowsOk ⟨80, 200, 235, 128, 14, 10, 328, byPair 58 37 2⟩ 14 24 9 7 9 0 2 7 6 14 7 130111 7 8192 16 9 512 [(7, 2), (7, 3), (7, 4), (7, 5), (7, 6)] [(2, 3), (3, 4), (4, 4), (5, 4), (6, 4), (2, 1)] l13_1_4h l13_1_4 56 64 = true := by decide +kernel
theorem l13_1_4_hard : hardAll 12 true 77 0 l13_1_4h = true := by decide +kernel
theorem l13_1_4_runs : codes true 77 0 l13_1_4 = true := by decide +kernel

end AsIf.Lgamma
