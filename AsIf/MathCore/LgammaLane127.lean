import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l10_1_2 : Marks := [
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(3859572, 3323163505, 10)]),
    ([],
      []),
    ([],
      [(4178884, 3323455641, 11)]),
    ([],
      []),
    ([],
      [(4358884, 3323620602, 13)]),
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

def l10_1_2h : List Nat := []

theorem l10_1_2_ok : rowsOk ⟨80, 275, 235, 128, 12, 13, 400, byPair 58 38 2⟩ 12 24 9 7 9 0 2 7 9 12 7 123391 4 1024 64 12 4096 [(3, 8), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9)] [(3, 1), (4, 5), (5, 5), (6, 5), (7, 5), (8, 5), (9, 3), (3, 1)] l10_1_2h l10_1_2 26 39 = true := by decide +kernel
theorem l10_1_2_hard : hardAll 12 true 74 0 l10_1_2h = true := by decide +kernel
theorem l10_1_2_runs : codes true 74 0 l10_1_2 = true := by decide +kernel

end AsIf.Lgamma
