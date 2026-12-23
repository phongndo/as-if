import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l2_10_0b : Marks := [
    ([(4, (.cols .cell .cell)), (5, (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) (.cols .cell .cell))),
      (6, (.cols .cell (.cols .cell .cell)))],
      [(6290520, 3209645604, 14), (6290935, 3194336276, 8)]),
    ([],
      [(8341751, 3235391203, 59)])]

def l2_10_0bh : List Nat := []

theorem l2_10_0b_ok : rowsOk ⟨88, 360, 343, 182, 14, 21, 484, byPair 58 18 66⟩ 14 9 9 7 17 6 7 4 12 14 4 4095 0 4 2031616 16 2096896 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12)] [(12, 8), (11, 8), (10, 8), (9, 8), (8, 8), (7, 8), (6, 8), (5, 8)] l2_10_0bh l2_10_0b 2 4 = true := by decide +kernel
theorem l2_10_0b_hard : hardAll 12 true 66 0 l2_10_0bh = true := by decide +kernel
theorem l2_10_0b_runs : codes true 66 0 l2_10_0b = true := by decide +kernel

end AsIf.Lgamma
