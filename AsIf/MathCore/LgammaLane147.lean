import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l11_3_0 : Marks := [
    ([],
      []),
    ([],
      [(1089502, 3329486721, 16)]),
    ([],
      []),
    ([],
      [(3244015, 3331996572, 12)]),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [])]

def l11_3_0h : List Nat := []

theorem l11_3_0_ok : rowsOk ⟨80, 285, 431, 226, 14, 12, 411, byPair 58 38 2⟩ 14 8 9 7 14 0 2 11 3 14 11 1044487 8 2048 4032 6 4096 [(8, 0), (8, 1), (8, 2), (8, 3)] [(3, 4), (2, 4), (1, 4), (0, 8)] l11_3_0h l11_3_0 0 8 = true := by decide +kernel
theorem l11_3_0_hard : hardAll 12 true 75 0 l11_3_0h = true := by decide +kernel
theorem l11_3_0_runs : codes true 75 0 l11_3_0 = true := by decide +kernel

def l12_0_0 : Marks := [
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

def l12_0_0h : List Nat := []

theorem l12_0_0_ok : rowsOk ⟨80, 285, 431, 226, 11, 11, 412, byPair 58 37 2⟩ 4 8 9 7 14 0 2 11 0 4 11 1046528 9 4096 1 5 32 [(9, 0)] [(0, 31)] l12_0_0h l12_0_0 0 8 = true := by decide +kernel
theorem l12_0_0_hard : hardAll 12 true 76 0 l12_0_0h = true := by decide +kernel
theorem l12_0_0_runs : codes true 76 0 l12_0_0 = true := by decide +kernel

end AsIf.Lgamma
