import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l3_8_0 : Marks := [
    ([],
      [(808410, 3240862339, 13), (878202, 3240704190, 4)]),
    ([],
      [(1925159, 3243106698, 4), (1926011, 3243103948, 4)]),
    ([],
      [(2898319, 3245752655, 14)]),
    ([],
      []),
    ([],
      []),
    ([],
      [(6072869, 3250058529, 10)]),
    ([],
      [(7142647, 3251453523, 8)]),
    ([],
      [])]

def l3_8_0h : List Nat := []

theorem l3_8_0_ok : rowsOk ⟨88, 285, 265, 143, 10, 20, 410, byPair 58 56 72⟩ 10 13 9 7 14 2 7 5 13 10 5 8191 0 8 786432 17 917504 [(0, 13)] [(13, 16)] l3_8_0h l3_8_0 0 8 = true := by decide +kernel
theorem l3_8_0_hard : hardAll 12 true 67 0 l3_8_0h = true := by decide +kernel
theorem l3_8_0_runs : codes true 67 0 l3_8_0 = true := by decide +kernel

def l3_9_0 : Marks := [
    ([],
      []),
    ([],
      []),
    ([],
      [(3032773, 3245334672, 25), (3046002, 3245240698, 22), (3068076, 3245038284, 16)]),
    ([],
      []),
    ([],
      []),
    ([],
      [(6204005, 3249784931, 19), (6220501, 3249699410, 15)]),
    ([],
      []),
    ([],
      [(8349315, 3252305471, 3)])]

def l3_9_0h : List Nat := []

theorem l3_9_0_ok : rowsOk ⟨88, 285, 265, 143, 10, 20, 410, byPair 58 56 72⟩ 10 14 9 7 14 2 7 5 13 10 5 8191 0 8 917504 17 1015808 [(0, 11), (0, 12), (0, 13)] [(13, 2), (12, 14), (11, 12)] l3_9_0h l3_9_0 0 8 = true := by decide +kernel
theorem l3_9_0_hard : hardAll 12 true 67 0 l3_9_0h = true := by decide +kernel
theorem l3_9_0_runs : codes true 67 0 l3_9_0 = true := by decide +kernel

end AsIf.Lgamma
