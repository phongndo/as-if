import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l1_45_0 : Marks := [
    ([(13, (.cols (.cols .cell .cell) .cell)), (14, (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)))],
      [(3827976, 1061450679, 6), (3877055, 1063569085, 3)]),
    ([(4, (.cols .cell (.cols .cell .cell)))],
      [(7885707, 3210391146, 13), (7972858, 3207841379, 9), (8068950, 3203780916, 3), (8072500, 3203455589, 3), (8081323, 3202628179, 2),
      (8115807, 3199108293, 0), (8120754, 3198561681, 0)])]

def l1_45_0h : List Nat := []

theorem l1_45_0_ok : rowsOk ⟨88, 441, 301, 161, 10, 22, 563, byPair 58 18 42⟩ 10 11 9 7 20 8 7 6 15 10 6 32767 0 2 3670016 18 3932160 [(0, 11), (0, 12), (0, 13), (0, 14), (0, 15)] [(15, 2), (14, 12)] l1_45_0h l1_45_0 0 2 = true := by decide +kernel
theorem l1_45_0_hard : hardAll 12 true 65 0 l1_45_0h = true := by decide +kernel
theorem l1_45_0_runs : codes true 65 0 l1_45_0 = true := by decide +kernel

def l1_46_0 : Marks := [
    ([(4, (.cols .cell .cell))],
      [(3949486, 1066424030, 2), (3990382, 1067841368, 0)]),
    ([(1, (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))) (.cols .cell (.cols .cell .cell))))),
      (2, (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell)))), (3, (.cols .cell (.cols .cell .cell))),
      (4, (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))) .cell))))))],
      [(8131728, 3197307112, 3), (8149880, 3194126739, 2), (8154959, 3192820035, 2), (8159831, 3191536513, 1), (8169119, 3189003372, 1),
      (8169779, 3188818874, 1), (8178576, 3184927862, 0), (8181215, 3183370867, 0), (8183731, 3181866058, 0), (8186111, 3180423830, 0),
      (8190142, 3176594162, 0), (8191689, 3174657023, 0)])]

def l1_46_0h : List Nat := []

theorem l1_46_0_ok : rowsOk ⟨88, 441, 339, 180, 12, 22, 563, byPair 58 18 42⟩ 12 8 9 7 20 8 7 5 14 12 5 16383 0 2 3932160 16 3997696 [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(14, 4)] l1_46_0h l1_46_0 0 2 = true := by decide +kernel
theorem l1_46_0_hard : hardAll 12 true 65 0 l1_46_0h = true := by decide +kernel
theorem l1_46_0_runs : codes true 65 0 l1_46_0 = true := by decide +kernel

def l1_47_0 : Marks := [
    ([],
      [])]

def l1_47_0h : List Nat := [4063146]

theorem l1_47_0_ok : rowsOk ⟨88, 441, 395, 208, 14, 22, 563, byPair 58 18 42⟩ 14 8 9 7 20 8 7 5 14 14 5 16383 0 2 3997696 16 4063232 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(14, 4)] l1_47_0h l1_47_0 0 1 = true := by decide +kernel
theorem l1_47_0_hard : hardAll 12 true 65 0 l1_47_0h = true := by decide +kernel
theorem l1_47_0_runs : codes true 65 0 l1_47_0 = true := by decide +kernel

end AsIf.Lgamma
