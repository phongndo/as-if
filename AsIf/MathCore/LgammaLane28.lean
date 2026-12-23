import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l2_1_0a : Marks := [
    ([(2, (.cols .cell (.cols .cell .cell))), (5, (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)))],
      [(4054, 1078219965, 33), (33214, 1064411036, 8), (46183, 1058730357, 5), (54012, 1055062192, 3)]),
    ([(11, (.cols .cell .cell)), (14, (.cols .cell .cell)), (15, (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))),
      (16, (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols .cell .cell)) .cell))),
      (17, (.cols (.cols .cell (.cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))) (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols .cell (.cols .cell (.cols .cell .cell)))) (.cols (.cols (.cols (.cols .cell .cell) .gone) (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell .cell) .cell))))) (.cols (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell .cell)) (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell))) (.cols .cell .cell))))) (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) (.cols .cell .cell)) (.cols .cell .cell)))),
      (18, (.cols .cell (.cols .cell .cell))), (20, (.cols (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell) (.cols .cell .cell))),
      (29, (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)))],
      [(2111173, 1045821207, 19), (2113035, 1034518318, 17), (2113921, 1021541301, 16), (2114386, 943232572, 16), (2114387, 3078131815, 16),
      (2114393, 3116418759, 16), (2114733, 3164944551, 16), (2118345, 3193369240, 14), (2128485, 3206276498, 9), (2136156, 3210052081, 7),
      (2145351, 3213280496, 5)])]

def l2_1_0ah : List Nat := []

theorem l2_1_0a_ok : rowsOk ⟨88, 360, 343, 182, 14, 21, 484, byPair 58 18 66⟩ 14 9 9 7 17 6 7 4 12 14 4 4095 0 4 256 16 65536 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12)] [(5, 7), (6, 8), (7, 8), (8, 8), (9, 8), (10, 8), (11, 8), (12, 8), (5, 1)] l2_1_0ah l2_1_0a 0 2 = true := by decide +kernel
theorem l2_1_0a_hard : hardAll 12 true 66 0 l2_1_0ah = true := by decide +kernel
theorem l2_1_0a_runs : codes true 66 0 l2_1_0a = true := by decide +kernel

end AsIf.Lgamma
