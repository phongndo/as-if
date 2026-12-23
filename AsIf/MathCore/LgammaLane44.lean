import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l4_3_0 : Marks := [
    ([],
      []),
    ([],
      [(593813, 3254693760, 13)]),
    ([],
      [(1149130, 3255630158, 5)]),
    ([],
      [(1678193, 3256422353, 4)]),
    ([],
      []),
    ([],
      []),
    ([],
      [(3246898, 3258807895, 5)]),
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

def l4_3_0h : List Nat := []

theorem l4_3_0_ok : rowsOk ⟨80, 234, 265, 143, 10, 19, 352, byPair 58 50 2⟩ 10 13 9 7 12 0 7 5 13 10 5 8191 0 16 65536 16 131072 [(0, 12), (0, 13)] [(12, 11), (13, 2), (12, 1)] l4_3_0h l4_3_0 0 16 = true := by decide +kernel
theorem l4_3_0_hard : hardAll 12 true 68 0 l4_3_0h = true := by decide +kernel
theorem l4_3_0_runs : codes true 68 0 l4_3_0 = true := by decide +kernel

def l4_4_0 : Marks := [
    ([],
      [(146522, 3253758012, 6)]),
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
      [(5398394, 3262348256, 5)]),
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

def l4_4_0h : List Nat := []

theorem l4_4_0_ok : rowsOk ⟨80, 234, 265, 143, 10, 19, 352, byPair 58 50 2⟩ 10 13 9 7 12 0 7 5 13 10 5 8191 0 16 131072 16 196608 [(0, 13)] [(13, 8)] l4_4_0h l4_4_0 0 16 = true := by decide +kernel
theorem l4_4_0_hard : hardAll 12 true 68 0 l4_4_0h = true := by decide +kernel
theorem l4_4_0_runs : codes true 68 0 l4_4_0 = true := by decide +kernel

def l4_5_0 : Marks := [
    ([],
      []),
    ([],
      [(758004, 3255206507, 3)]),
    ([],
      [(1259576, 3255928529, 6), (1282221, 3255970490, 3)]),
    ([],
      []),
    ([],
      [(2297158, 3257473619, 7)]),
    ([],
      []),
    ([],
      []),
    ([],
      [(3882856, 3259944872, 6)]),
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

def l4_5_0h : List Nat := []

theorem l4_5_0_ok : rowsOk ⟨80, 234, 239, 130, 9, 19, 352, byPair 58 50 2⟩ 9 12 9 7 12 0 7 5 13 9 5 8191 0 16 196608 16 262144 [(0, 13)] [(13, 8)] l4_5_0h l4_5_0 0 16 = true := by decide +kernel
theorem l4_5_0_hard : hardAll 12 true 68 0 l4_5_0h = true := by decide +kernel
theorem l4_5_0_runs : codes true 68 0 l4_5_0 = true := by decide +kernel

end AsIf.Lgamma
