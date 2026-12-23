import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l17_1_0 : Marks := [
    ([],
      []),
    ([],
      [(243426, 3383886772, 29)]),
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
      [(958634, 3384946391, 21)]),
    ([],
      [(1109346, 3385170571, 29), (1171116, 3385262537, 19)]),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(1766838, 3386151998, 9)]),
    ([],
      [(1852848, 3386280789, 15), (1874364, 3386313010, 3)]),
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

def l17_1_0h : List Nat := []

theorem l17_1_0_ok : rowsOk ⟨80, 160, 235, 128, 7, 6, 293, byPair 58 35 2⟩ 4 24 9 7 9 0 1 7 0 4 7 131008 11 131072 32 5 64 [(8, 0), (9, 0), (10, 0), (11, 0)] [(0, 32)] l17_1_0h l17_1_0 0 22 = true := by decide +kernel
theorem l17_1_0_hard : hardAll 12 true 81 0 l17_1_0h = true := by decide +kernel
theorem l17_1_0_runs : codes true 81 0 l17_1_0 = true := by decide +kernel

end AsIf.Lgamma
