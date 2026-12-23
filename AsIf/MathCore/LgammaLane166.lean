import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l13_2_3 : Marks := [
    ([],
      [(5991158, 3354034650, 12)]),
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
      [(7092166, 3355353923, 3), (7170676, 3355445903, 14)]),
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

def l13_2_3h : List Nat := []

theorem l13_2_3_ok : rowsOk ⟨80, 200, 235, 128, 14, 10, 328, byPair 58 37 2⟩ 14 24 9 7 9 0 2 7 6 14 7 130111 7 8192 512 9 992 [(7, 3), (7, 4), (7, 5), (7, 6)] [(6, 4), (5, 4), (4, 4), (3, 4)] l13_2_3h l13_2_3 45 60 = true := by decide +kernel
theorem l13_2_3_hard : hardAll 12 true 77 0 l13_2_3h = true := by decide +kernel
theorem l13_2_3_runs : codes true 77 0 l13_2_3 = true := by decide +kernel

end AsIf.Lgamma
