import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l1_2_0 : Marks := [
    ([],
      [(137419, 1076663671, 9), (174415, 1075633587, 6)]),
    ([(3, (.cols .cell .cell)), (16, (.cols .cell .cell))],
      [(4285131, 1073801680, 15), (4369413, 1068159164, 6)])]

def l1_2_0h : List Nat := []

theorem l1_2_0_ok : rowsOk ⟨88, 441, 339, 180, 12, 22, 563, byPair 58 18 42⟩ 12 11 9 7 20 8 7 5 14 12 5 16383 0 2 65536 18 262144 [(0, 12), (0, 13), (0, 14)] [(12, 3), (13, 10), (14, 6), (12, 1)] l1_2_0h l1_2_0 0 2 = true := by decide +kernel
theorem l1_2_0_hard : hardAll 12 true 65 0 l1_2_0h = true := by decide +kernel
theorem l1_2_0_runs : codes true 65 0 l1_2_0 = true := by decide +kernel

def l1_3_0 : Marks := [
    ([],
      [(337068, 1071756046, 11), (348917, 1071450007, 10), (402912, 1070171622, 7), (414483, 1069919346, 6), (438586, 1069415045, 5)]),
    ([(2, (.cols .cell .cell)), (3, (.cols (.cols .cell .cell) (.cols .cell .cell))), (8, (.cols .cell .cell)),
      (9, (.cols .cell (.cols .cell .cell)))],
      [(4464134, 1063295579, 15), (4485724, 1061913142, 14), (4529424, 1059388850, 11), (4582463, 1056460773, 8), (4588773, 1055870546, 7),
      (4592781, 1055500241, 7), (4595963, 1055208741, 7), (4598536, 1054974615, 7), (4636954, 1051636222, 4), (4644020, 1051052069, 4),
      (4672799, 1048758881, 2), (4683272, 1047337028, 2), (4691460, 1046104835, 1), (4692184, 1045996805, 1)])]

def l1_3_0h : List Nat := []

theorem l1_3_0_ok : rowsOk ⟨88, 441, 283, 152, 10, 22, 563, byPair 58 18 42⟩ 10 11 9 7 20 8 7 5 14 10 5 16383 0 2 262144 18 524288 [(0, 12), (0, 13), (0, 14)] [(14, 16)] l1_3_0h l1_3_0 0 2 = true := by decide +kernel
theorem l1_3_0_hard : hardAll 12 true 65 0 l1_3_0h = true := by decide +kernel
theorem l1_3_0_runs : codes true 65 0 l1_3_0 = true := by decide +kernel

def l1_4_0 : Marks := [
    ([],
      [(535256, 1067631556, 0)]),
    ([(1, (.cols (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))) (.cols (.cols .cell .cell) .cell)))],
      [(4721074, 1041802753, 0), (4727619, 1040882847, 0), (4739249, 1038361176, 0), (4742773, 1037399182, 0), (4743490, 1037204171, 0)])]

def l1_4_0h : List Nat := []

theorem l1_4_0_ok : rowsOk ⟨88, 441, 301, 161, 10, 22, 563, byPair 58 18 42⟩ 10 7 9 7 20 8 7 6 15 10 6 32767 0 2 524288 15 557056 [(0, 10), (0, 11), (0, 12), (0, 13), (0, 15)] [(15, 1)] l1_4_0h l1_4_0 0 2 = true := by decide +kernel
theorem l1_4_0_hard : hardAll 12 true 65 0 l1_4_0h = true := by decide +kernel
theorem l1_4_0_runs : codes true 65 0 l1_4_0 = true := by decide +kernel

def l1_5_0 : Marks := [
    ([],
      []),
    ([(1, (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols (.cols .cell .cell) .cell))) (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols (.cols (.cols .cell .cell) .cell) .cell)))))],
      [(4752519, 1034768870, 0), (4755818, 1033888370, 0), (4757174, 1033527876, 0), (4758629, 1033141979, 0), (4764574, 1031351191, 0),
      (4765342, 1030948593, 0), (4765672, 1030775760, 0), (4768835, 1029123975, 0), (4776596, 1025107340, 0), (4776783, 1025011189, 0),
      (4777044, 1024877037, 0), (4780429, 1022874511, 0), (4781614, 1021664471, 0), (4781673, 1021604285, 0), (4783766, 1019472924, 0)])]

def l1_5_0h : List Nat := [4759797]

theorem l1_5_0_ok : rowsOk ⟨88, 441, 301, 161, 10, 22, 563, byPair 58 18 42⟩ 10 7 9 7 20 8 7 6 15 10 6 32767 0 2 557056 15 589824 [(0, 9), (0, 10), (0, 11), (0, 12), (0, 15)] [(15, 1)] l1_5_0h l1_5_0 0 2 = true := by decide +kernel
theorem l1_5_0_hard : hardAll 12 true 65 0 l1_5_0h = true := by decide +kernel
theorem l1_5_0_runs : codes true 65 0 l1_5_0 = true := by decide +kernel

def l1_6_0 : Marks := [
    ([],
      [])]

def l1_6_0h : List Nat := []

theorem l1_6_0_ok : rowsOk ⟨88, 441, 301, 161, 10, 22, 563, byPair 58 18 42⟩ 10 7 9 7 20 8 7 6 15 10 6 32767 0 2 589824 15 622592 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 15)] [(15, 1)] l1_6_0h l1_6_0 0 1 = true := by decide +kernel
theorem l1_6_0_hard : hardAll 12 true 65 0 l1_6_0h = true := by decide +kernel
theorem l1_6_0_runs : codes true 65 0 l1_6_0 = true := by decide +kernel

end AsIf.Lgamma
