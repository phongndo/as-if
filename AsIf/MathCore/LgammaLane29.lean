import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l2_1_0b : Marks := [
    ([(37, (.cols (.cols .cell .cell) .cell)),
      (38, (.cols (.cols (.cols .cell (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) .cell)) (.cols .cell (.cols .cell (.cols .cell (.cols (.cols (.cols .cell .gone) (.cols .cell .cell)) (.cols .cell .cell)))))) (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) (.cols .cell .cell)) .cell)))],
      [(4196702, 1044704480, 39), (4196794, 1042172485, 39), (4197164, 1015068048, 37), (4197177, 1010232505, 37), (4197208, 970213588, 37),
      (4197209, 947550166, 37), (4197476, 3182719352, 36)]),
    ([(57, (.cols .cell .cell)), (58, .cell), (59, (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) .cell)),
      (60, (.cols .cell (.cols .cell .cell))), (61, (.cols .cell (.cols .cell .cell)))],
      [(6291872, 3106089012, 58)])]

def l2_1_0bh : List Nat := []

theorem l2_1_0b_ok : rowsOk ⟨88, 360, 343, 182, 14, 21, 484, byPair 58 18 66⟩ 14 9 9 7 17 6 7 4 12 14 4 4095 0 4 256 16 65536 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12)] [(5, 7), (6, 8), (7, 8), (8, 8), (9, 8), (10, 8), (11, 8), (12, 8), (5, 1)] l2_1_0bh l2_1_0b 2 4 = true := by decide +kernel
theorem l2_1_0b_hard : hardAll 12 true 66 0 l2_1_0bh = true := by decide +kernel
theorem l2_1_0b_runs : codes true 66 0 l2_1_0b = true := by decide +kernel

end AsIf.Lgamma
