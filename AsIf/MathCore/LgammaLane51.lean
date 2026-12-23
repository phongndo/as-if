import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l2_3_0a : Marks := [
    ([(3, (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))))],
      [(273501, 3215447175, 18), (275219, 3215507258, 18), (366238, 3218278357, 10), (392106, 3218947856, 8), (392265, 3218951839, 8),
      (408936, 3219361229, 7), (508143, 3221365096, 1)])]

def l2_3_0ah : List Nat := [319675, 323243]

theorem l2_3_0a_ok : rowsOk ⟨88, 360, 255, 138, 9, 21, 484, byPair 58 18 66⟩ 9 13 9 7 17 6 7 5 14 9 5 16383 0 4 262144 18 524288 [(0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(13, 7), (14, 12), (13, 1)] l2_3_0ah l2_3_0a 0 1 = true := by decide +kernel
theorem l2_3_0a_hard : hardAll 12 true 66 0 l2_3_0ah = true := by decide +kernel
theorem l2_3_0a_runs : codes true 66 0 l2_3_0a = true := by decide +kernel

end AsIf.Lgamma
