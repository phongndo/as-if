import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l2_10_0a : Marks := [
    ([(47, (.cols .cell .cell)), (48, (.cols (.cols (.cols .cell .cell) .cell) .cell)),
      (49, (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols (.cols .cell .cell) (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols (.cols .cell .cell) (.cols .cell .gone)) (.cols (.cols .gone .cell) (.cols .cell .cell)))))) (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)) (.cols (.cols .cell .cell) (.cols .cell (.cols .cell (.cols .cell .cell))))) (.cols .cell .cell)))) (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell))) .cell))))) (.cols (.cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))) (.cols .cell .cell)) (.cols (.cols .cell (.cols .cell .cell)) .cell)))),
      (50, (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell))), (59, (.cols .cell .cell))],
      [(2059340, 3208483442, 57), (2070777, 3200752901, 52), (2074194, 3196192496, 51), (2079321, 3149099329, 48), (2079407, 3124413597, 48),
      (2079415, 3112998153, 48), (2079417, 3106187120, 48), (2079418, 3100953009, 48), (2079419, 3091236247, 48), (2079420, 924987000, 48),
      (2079421, 948490271, 48), (2079422, 956128292, 48), (2079440, 982713740, 48), (2079460, 991066308, 48), (2079475, 994656083, 48),
      (2079582, 1007965868, 48), (2079740, 1016273364, 48), (2079880, 1020545418, 48)]),
    ([(25, (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell))), (26, (.cols (.cols (.cols .cell .cell) .cell) .cell)),
      (27, (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell)),
      (28, (.cols (.cols .cell (.cols .cell (.cols (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)) .cell))) (.cols (.cols (.cols .cell (.cols (.cols .cell (.cols (.cols .cell .cell) (.cols .cell .cell))) (.cols (.cols (.cols .gone .cell) (.cols .cell .cell)) (.cols .cell .cell)))) (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell) .cell)))),
      (29, (.cols .cell (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)))), (31, (.cols .cell (.cols .cell .cell))),
      (51, (.cols .cell (.cols .cell .cell)))],
      [(4189523, 3204155922, 33), (4191384, 954824222, 27), (4191417, 1010536013, 27), (4191902, 1044880292, 25)])]

def l2_10_0ah : List Nat := []

theorem l2_10_0a_ok : rowsOk ⟨88, 360, 343, 182, 14, 21, 484, byPair 58 18 66⟩ 14 9 9 7 17 6 7 4 12 14 4 4095 0 4 2031616 16 2096896 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12)] [(12, 8), (11, 8), (10, 8), (9, 8), (8, 8), (7, 8), (6, 8), (5, 8)] l2_10_0ah l2_10_0a 0 2 = true := by decide +kernel
theorem l2_10_0a_hard : hardAll 12 true 66 0 l2_10_0ah = true := by decide +kernel
theorem l2_10_0a_runs : codes true 66 0 l2_10_0a = true := by decide +kernel

end AsIf.Lgamma
