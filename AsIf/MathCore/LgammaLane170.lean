import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l14_0_2 : Marks := [
    ([],
      [(3238969, 3360180279, 9)]),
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
      [(4071097, 3361227319, 3)]),
    ([],
      [(4271637, 3361480570, 15), (4275818, 3361485955, 6)]),
    ([],
      [(4393635, 3361635025, 3)]),
    ([],
      []),
    ([],
      [(4654621, 3361965574, 13)])]

def l14_0_2h : List Nat := []

theorem l14_0_2_ok : rowsOk ⟨80, 175, 235, 128, 14, 9, 305, byPair 58 37 2⟩ 14 24 9 7 9 0 2 7 5 14 7 130591 8 16384 1 8 256 [(5, 3), (6, 3), (7, 3), (8, 0), (8, 1), (8, 2), (8, 3), (8, 4), (8, 5)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (0, 1)] l14_0_2h l14_0_2 24 36 = true := by decide +kernel
theorem l14_0_2_hard : hardAll 12 true 78 0 l14_0_2h = true := by decide +kernel
theorem l14_0_2_runs : codes true 78 0 l14_0_2 = true := by decide +kernel

end AsIf.Lgamma
