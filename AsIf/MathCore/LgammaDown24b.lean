import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf`: inputs between `-1/2` and 0. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 119, negative inputs, part 2. -/
def n119_2 : Marks := [
    ([],
      [(4461140, 1084483880, 27), (4803163, 1084428986, 22), (4864543, 1084419285, 21), (4985783, 1084400258, 19), (5014759, 1084395735, 19),
      (5298217, 1084352010, 15), (5321637, 1084348438, 14), (5354290, 1084343467, 14), (6088918, 1084234679, 3), (6170740, 1084222908, 1),
      (6182092, 1084221280, 1)])]

def n119_2h : List Nat := []

theorem n119_2_ok : partOk (fun L => smallG 80 18 L true 110 nearOne) ⟨80, 360, 159, 90, 5, 23, 467, byPair 0 14 9⟩ 5 56 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12), (0, 11), (0, 10), (0, 9), (0, 8)] n119_2h n119_2 2 3 = true := by decide +kernel
theorem n119_2_runs : codes true 56 0 n119_2 = true := by decide +kernel
theorem n119_2_hard : hardAll 12 true 56 0 n119_2h = true := by decide +kernel

/-- The exponent field 119, negative inputs, part 3. -/
def n119_3 : Marks := [
    ([],
      [(6496874, 1084176636, 28), (6911319, 1084119283, 22), (7280709, 1084069466, 16), (7342446, 1084061254, 15), (7429240, 1084049766, 14),
      (7639762, 1084022160, 11), (7731647, 1084010224, 10), (7792487, 1084002360, 9), (7977931, 1083978569, 6)])]

def n119_3h : List Nat := []

theorem n119_3_ok : partOk (fun L => smallG 80 18 L true 110 nearOne) ⟨80, 360, 159, 90, 5, 23, 467, byPair 0 14 9⟩ 5 56 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12), (0, 11), (0, 10), (0, 9), (0, 8)] n119_3h n119_3 3 4 = true := by decide +kernel
theorem n119_3_runs : codes true 56 0 n119_3 = true := by decide +kernel
theorem n119_3_hard : hardAll 12 true 56 0 n119_3h = true := by decide +kernel

end AsIf.Lgamma
