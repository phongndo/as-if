import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l10_2_3 : Marks := [
    ([],
      [(5127053, 3324329640, 20), (5207400, 3324404808, 27), (5218123, 3324412165, 7)]),
    ([],
      [(5299713, 3324488881, 14), (5363690, 3324549580, 25)]),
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
      [])]

def l10_2_3h : List Nat := []

theorem l10_2_3_ok : rowsOk ⟨80, 275, 235, 128, 12, 13, 400, byPair 58 38 2⟩ 12 24 9 7 9 0 2 7 9 12 7 123391 4 1024 4096 12 8128 [(2, 8), (2, 9), (3, 8), (3, 9), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9)] [(9, 3), (8, 5), (7, 5), (6, 5), (5, 5), (4, 5), (3, 2)] l10_2_3h l10_2_3 39 52 = true := by decide +kernel
theorem l10_2_3_hard : hardAll 12 true 74 0 l10_2_3h = true := by decide +kernel
theorem l10_2_3_runs : codes true 74 0 l10_2_3 = true := by decide +kernel

end AsIf.Lgamma
