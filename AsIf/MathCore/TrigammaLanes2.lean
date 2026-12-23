import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 2, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def laneH_4Cuts : Marks := [([(1, .cell), (2, .cell), (3, .cell), (5, .cell), (6, .cell), (7, .cell), (8, .cell), (9, .cell), (11, .cell), (14, .cell), (15, .cell), (16, .cell),
  (17, .cell), (18, .cell), (19, .cell), (20, .cell), (22, .cell), (23, .cell), (24, .cell), (25, .cell), (26, .cell), (27, .cell), (28, .cell), (29,
  .cell), (30, .cell), (31, .cell)], [(12706072, 1100969850, 28), (12780373, 1101296518, 25), (12796984, 1101372148, 25), (12824140, 1101497919, 24),
  (12843320, 1101588372, 24), (12948285, 1102108453, 20), (13092268, 1102897500, 16), (13195990, 1103527286, 13), (13266214, 1103986394, 11),
  (13301722, 1104229402, 10), (13318253, 1104345141, 9), (13361159, 1104653555, 8), (13384022, 1104822775, 7), (13404380, 1104976403, 6), (13523444,
  1105934290, 3), (13543254, 1106104154, 2), (13586336, 1106484686, 1), (13610895, 1106708677, 0), (13614755, 1106744363, 0)])]

theorem laneH_4Sweep : slices ⟨90, 805, 211, 116, 7, 24, 935, byLoss 142⟩ (poles 90 7) (bulk 90 11 10) (slow 90 35 10) 7 15 7 7 32767 0 0 12582912 20
  13631488 [(0, 15)] [(15, 32)] [] laneH_4Cuts 0 1 = true :=
  by decide +kernel

theorem laneH_4Table : hardAll true 63 (8388608) [] = true :=
  by decide +kernel

theorem laneH_4Codes0 : codesOn true 63 (8388608) 0 19 laneH_4Cuts = true :=
  by decide +kernel

theorem laneH_4Codes : codes true 63 (8388608) laneH_4Cuts = true :=
  codes_all (n := 19) laneH_4Codes0 (by decide +kernel)

def laneH_5Cuts : Marks := [([(2, .cols .cell (.cols .cell (.cols .cell .cell))), (4, .cell), (5, .cell), (6, .cell), (9, .cell), (19, .cell), (20, .cell), (21, .cell), (23,
  .cell), (24, .cell), (25, .cell), (26, .cell), (27, .cell), (29, .cell), (31, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell), (32,
  .cell)], [(13632918, 1106914069, 31), (13756714, 1107725323, 28), (13797913, 1107949220, 26), (13824645, 1108099579, 26), (13829376, 1108126621,
  25), (13886830, 1108465768, 24), (13965697, 1108965865, 21), (14003883, 1109223583, 20), (14065292, 1109661232, 18), (14137239, 1110213566, 16),
  (14330573, 1111947954, 10), (14340755, 1112050950, 10), (14454433, 1113294724, 6), (14464003, 1113407905, 6), (14558485, 1114605294, 3)])]

theorem laneH_5Sweep : slices ⟨90, 805, 211, 116, 7, 24, 935, byLoss 142⟩ (poles 90 7) (bulk 90 11 10) (slow 90 35 10) 7 15 7 7 32767 0 0 13631488 20
  14680064 [(0, 11), (0, 12), (0, 13), (0, 14), (0, 15)] [(15, 32)] [] laneH_5Cuts 0 1 = true :=
  by decide +kernel

theorem laneH_5Table : hardAll true 63 (8388608) [] = true :=
  by decide +kernel

theorem laneH_5Codes0 : codesOn true 63 (8388608) 0 15 laneH_5Cuts = true :=
  by decide +kernel

theorem laneH_5Codes : codes true 63 (8388608) laneH_5Cuts = true :=
  codes_all (n := 15) laneH_5Codes0 (by decide +kernel)

def laneH_6Cuts : Marks := [([(12, .cell), (14, .cols (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)) (.cols (.cols .cell .cell) .cell)), (15, .cols .cell .cell),
  (18, .cell), (30, .cell), (32, .cell)], [(14770804, 1116813066, 29), (14837741, 1117455983, 27), (14839811, 1117476935, 27), (14880950, 1117907688,
  25), (14892599, 1118034821, 25), (14974052, 1118993807, 23), (15049621, 1120007638, 20), (15109838, 1120916193, 18), (15159992, 1121751711, 17),
  (15193769, 1122359720, 16), (15237566, 1123208491, 14), (15258219, 1123634461, 14), (15266127, 1123802209, 14), (15636390, 1130031929, 2),
  (15656757, 1130551856, 2)])]

theorem laneH_6Sweep : slices ⟨90, 805, 241, 131, 8, 24, 935, byLoss 142⟩ (poles 90 8) (bulk 90 11 10) (slow 90 35 10) 7 15 8 7 32767 0 0 14680064 20
  15728640 [(0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (0, 15)] [(15, 32)] [] laneH_6Cuts 0 1 = true :=
  by decide +kernel

theorem laneH_6Table : hardAll true 63 (8388608) [] = true :=
  by decide +kernel

theorem laneH_6Codes0 : codesOn true 63 (8388608) 0 15 laneH_6Cuts = true :=
  by decide +kernel

theorem laneH_6Codes : codes true 63 (8388608) laneH_6Cuts = true :=
  codes_all (n := 15) laneH_6Codes0 (by decide +kernel)

end AsIf.Trigamma
