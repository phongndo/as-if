import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l18_0_0 : Marks := [
    ([],
      [(51942, 3392724213, 9)]),
    ([],
      [(251181, 3393035390, 2)]),
    ([],
      [(302246, 3393115234, 9)]),
    ([],
      []),
    ([],
      []),
    ([],
      [(765313, 3393840983, 14)]),
    ([],
      []),
    ([],
      [(1042922, 3394277496, 5)]),
    ([],
      [(1049475, 3394287808, 12)]),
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
      [(2067909, 3395897780, 10)]),
    ([],
      []),
    ([],
      [(2329800, 3396313842, 7), (2350444, 3396346674, 3)]),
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
      [(3131150, 3397489030, 1)]),
    ([],
      []),
    ([],
      [])]

def l18_0_0h : List Nat := []

theorem l18_0_0_ok : rowsOk ⟨80, 160, 235, 128, 7, 5, 294, byPair 58 35 2⟩ 4 23 9 7 9 0 1 7 0 4 7 131040 12 262144 1 4 16 [(12, 0)] [(0, 15)] l18_0_0h l18_0_0 0 26 = true := by decide +kernel
theorem l18_0_0_hard : hardAll 12 true 82 0 l18_0_0h = true := by decide +kernel
theorem l18_0_0_runs : codes true 82 0 l18_0_0 = true := by decide +kernel

def l18_0_1 : Marks := [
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
      [(4240133, 3398379022, 10)]),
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
      [(5045868, 3399029502, 3)]),
    ([],
      []),
    ([],
      [(5359854, 3399283816, 1)]),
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

def l18_0_1h : List Nat := []

theorem l18_0_1_ok : rowsOk ⟨80, 160, 235, 128, 7, 5, 294, byPair 58 35 2⟩ 4 23 9 7 9 0 1 7 0 4 7 131040 12 262144 1 4 16 [(12, 0)] [(0, 15)] l18_0_1h l18_0_1 26 52 = true := by decide +kernel
theorem l18_0_1_hard : hardAll 12 true 82 0 l18_0_1h = true := by decide +kernel
theorem l18_0_1_runs : codes true 82 0 l18_0_1 = true := by decide +kernel

end AsIf.Lgamma
