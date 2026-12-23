import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l4_6_0 : Marks := [
    ([],
      [(327242, 3254366004, 0)]),
    ([],
      []),
    ([],
      [(1345446, 3256061708, 3)]),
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
      [(5525738, 3262613497, 5), (5555714, 3262652675, 1)]),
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

def l4_6_0h : List Nat := [284832]

theorem l4_6_0_ok : rowsOk ⟨80, 234, 239, 130, 9, 19, 352, byPair 58 50 2⟩ 9 12 9 7 12 0 7 5 13 9 5 8191 0 16 262144 16 327680 [(0, 13)] [(13, 8)] l4_6_0h l4_6_0 0 16 = true := by decide +kernel
theorem l4_6_0_hard : hardAll 12 true 68 0 l4_6_0h = true := by decide +kernel
theorem l4_6_0_runs : codes true 68 0 l4_6_0 = true := by decide +kernel

def l4_7_0 : Marks := [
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
      [(2963076, 3258483063, 6)]),
    ([],
      []),
    ([],
      []),
    ([],
      [(4532563, 3260967643, 6)]),
    ([],
      []),
    ([],
      [(5606012, 3262696733, 3), (5621862, 3262703860, 1)]),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(8249149, 3265159437, 1)])]

def l4_7_0h : List Nat := []

theorem l4_7_0_ok : rowsOk ⟨80, 234, 265, 143, 10, 19, 352, byPair 58 50 2⟩ 10 13 9 7 12 0 7 5 13 10 5 8191 0 16 327680 16 393216 [(0, 13)] [(13, 8)] l4_7_0h l4_7_0 0 16 = true := by decide +kernel
theorem l4_7_0_hard : hardAll 12 true 68 0 l4_7_0h = true := by decide +kernel
theorem l4_7_0_runs : codes true 68 0 l4_7_0 = true := by decide +kernel

def l4_8_0 : Marks := [
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(2549679, 3257648001, 1)]),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(5149082, 3261832071, 6)]),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(7735842, 3264707383, 13)]),
    ([],
      [])]

def l4_8_0h : List Nat := []

theorem l4_8_0_ok : rowsOk ⟨80, 234, 265, 143, 10, 19, 352, byPair 58 50 2⟩ 10 13 9 7 12 0 7 5 13 10 5 8191 0 16 393216 16 458752 [(0, 12), (0, 13)] [(13, 2), (12, 12)] l4_8_0h l4_8_0 0 16 = true := by decide +kernel
theorem l4_8_0_hard : hardAll 12 true 68 0 l4_8_0h = true := by decide +kernel
theorem l4_8_0_runs : codes true 68 0 l4_8_0 = true := by decide +kernel

end AsIf.Lgamma
