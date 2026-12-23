import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l22_0_0d : Marks := [
    ([],
      []),
    ([],
      []),
    ([],
      [(5913357, 3435765972, 0)]),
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
      [(6130441, 3435980211, 0)]),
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
      [(6364133, 3436211067, 0)]),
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
      [(7058799, 3436898656, 0)]),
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

def l22_0_0dh : List Nat := []

theorem l22_0_0d_ok : rowsOk ⟨80, 112, 151, 86, 5, 1, 250, byPair 58 35 2⟩ 4 24 9 7 7 0 1 5 0 4 5 32766 14 4194304 1 0 2 [(14, 0)] [(0, 1)] l22_0_0dh l22_0_0d 178 221 = true := by decide +kernel
theorem l22_0_0d_hard : hardAll 12 true 86 0 l22_0_0dh = true := by decide +kernel
theorem l22_0_0d_runs : codes true 86 0 l22_0_0d = true := by decide +kernel

end AsIf.Lgamma
