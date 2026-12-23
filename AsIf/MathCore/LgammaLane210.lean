import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l19_1_0 : Marks := [
    ([],
      []),
    ([],
      [(209514, 3402103832, 5)]),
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
      [(1130014, 3403627970, 1)]),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(1644830, 3404485314, 1)]),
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
      [(2396236, 3405742548, 3)]),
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

def l19_1_0h : List Nat := []

theorem l19_1_0_ok : rowsOk ⟨80, 160, 235, 128, 7, 4, 295, byPair 58 35 2⟩ 4 24 9 7 9 0 1 7 0 4 7 131056 13 524288 8 3 16 [(13, 0)] [(0, 8)] l19_1_0h l19_1_0 0 26 = true := by decide +kernel
theorem l19_1_0_hard : hardAll 12 true 83 0 l19_1_0h = true := by decide +kernel
theorem l19_1_0_runs : codes true 83 0 l19_1_0 = true := by decide +kernel

def l19_1_1 : Marks := [
    ([],
      []),
    ([],
      []),
    ([],
      [(3734664, 3406886382, 7)]),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(4395272, 3407446446, 7)]),
    ([],
      [(4478969, 3407517560, 6)]),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(5150552, 3408089383, 7)]),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(5671256, 3408534178, 7)]),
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

def l19_1_1h : List Nat := []

theorem l19_1_1_ok : rowsOk ⟨80, 160, 235, 128, 7, 4, 295, byPair 58 35 2⟩ 4 24 9 7 9 0 1 7 0 4 7 131056 13 524288 8 3 16 [(13, 0)] [(0, 8)] l19_1_1h l19_1_1 26 52 = true := by decide +kernel
theorem l19_1_1_hard : hardAll 12 true 83 0 l19_1_1h = true := by decide +kernel
theorem l19_1_1_runs : codes true 83 0 l19_1_1 = true := by decide +kernel

def l19_1_2 : Marks := [
    ([],
      [(6912586, 3409599328, 5)]),
    ([],
      [(7006009, 3409679753, 6), (7050383, 3409717963, 0)]),
    ([],
      []),
    ([],
      []),
    ([],
      [(7369275, 3409992812, 4)]),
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

def l19_1_2h : List Nat := []

theorem l19_1_2_ok : rowsOk ⟨80, 160, 235, 128, 7, 4, 295, byPair 58 35 2⟩ 4 24 9 7 9 0 1 7 0 4 7 131056 13 524288 8 3 16 [(13, 0)] [(0, 8)] l19_1_2h l19_1_2 52 64 = true := by decide +kernel
theorem l19_1_2_hard : hardAll 12 true 83 0 l19_1_2h = true := by decide +kernel
theorem l19_1_2_runs : codes true 83 0 l19_1_2 = true := by decide +kernel

end AsIf.Lgamma
