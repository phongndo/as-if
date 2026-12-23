import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l17_1_1 : Marks := [
    ([],
      [(2927548, 3387897370, 3)]),
    ([],
      []),
    ([],
      []),
    ([],
      [(3305200, 3388468548, 15)]),
    ([],
      []),
    ([(17, (.rows .cell (.rows .cell (.rows .cell .cell))))],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [(4015272, 3389272101, 23)]),
    ([],
      [(4070263, 3389313949, 8)]),
    ([],
      []),
    ([],
      []),
    ([],
      [(4499123, 3389640851, 12)]),
    ([],
      [(4689597, 3389786323, 2)]),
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

def l17_1_1h : List Nat := []

theorem l17_1_1_ok : rowsOk ⟨80, 160, 235, 128, 7, 6, 293, byPair 58 35 2⟩ 4 24 9 7 9 0 1 7 0 4 7 131008 11 131072 32 5 64 [(8, 0), (9, 0), (10, 0), (11, 0)] [(0, 32)] l17_1_1h l17_1_1 22 44 = true := by decide +kernel
theorem l17_1_1_hard : hardAll 12 true 81 0 l17_1_1h = true := by decide +kernel
theorem l17_1_1_runs : codes true 81 0 l17_1_1 = true := by decide +kernel

end AsIf.Lgamma
