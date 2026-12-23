import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 3, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def laneH_7Cuts : Marks := [([(1, .cols .cell (.cols .cell (.cols .cell .cell))), (4, .cell), (6, .cols .cell .cell), (7, .cols .cell (.cols (.cols .cell .cell) .cell)), (16,
  .cols (.cols .cell .cell) .cell)], [(15910204, 1136429863, 10), (15918096, 1136656320, 10), (15943273, 1137422234, 9), (15981503, 1138727200, 8),
  (16023195, 1140382649, 7), (16237316, 1148326277, 0)])]

theorem laneH_7Sweep : slices ⟨90, 805, 301, 161, 10, 24, 935, byLoss 142⟩ (poles 90 10) (bulk 90 9 10) (slow 90 35 10) 7 15 10 7 32767 0 0 15728640
  19 16252928 [(0, 12), (0, 13), (0, 14), (0, 15)] [(15, 16)] [] laneH_7Cuts 0 1 = true :=
  by decide +kernel

theorem laneH_7Table : hardAll true 63 (8388608) [] = true :=
  by decide +kernel

theorem laneH_7Codes0 : codesOn true 63 (8388608) 0 6 laneH_7Cuts = true :=
  by decide +kernel

theorem laneH_7Codes : codes true 63 (8388608) laneH_7Cuts = true :=
  codes_all (n := 6) laneH_7Codes0 (by decide +kernel)

def laneH_8Cuts : Marks := [([(1, .cols .cell .cell), (5, .cols .cell .cell), (6, .cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))), (9, .cols .cell .cell), (10,
  .cols .cell (.cols .cell .cell))], [(16258073, 1149428005, 9), (16302793, 1151116980, 8), (16408000, 1157707541, 5)])]

theorem laneH_8Sweep : slices ⟨90, 805, 331, 176, 11, 24, 935, byLoss 142⟩ (poles 90 11) (bulk 90 8 10) (slow 90 35 10) 7 15 11 7 32767 0 0 16252928
  18 16515072 [(0, 11), (0, 12), (0, 13), (0, 14), (0, 15)] [(15, 6), (14, 4)] [] laneH_8Cuts 0 1 = true :=
  by decide +kernel

theorem laneH_8Table : hardAll true 63 (8388608) [] = true :=
  by decide +kernel

theorem laneH_8Codes0 : codesOn true 63 (8388608) 0 3 laneH_8Cuts = true :=
  by decide +kernel

theorem laneH_8Codes : codes true 63 (8388608) laneH_8Cuts = true :=
  codes_all (n := 3) laneH_8Codes0 (by decide +kernel)

def laneH_9Cuts : Marks := [([(1, .cell), (2, .cell), (4, .cell), (8, .cell), (46, .cols .cell .cell), (50, .cols .cell .cell), (51, .cols .cell .cell), (53, .cols .cell .cell),
  (56, .cols .cell (.cols .cell .cell)), (57, .cols .cell .cell), (58, .cols (.cols .cell .cell) .cell), (59, .cols .cell .cell), (61, .cols .cell
  (.cols .cell (.cols .cell (.cols .cell .cell)))), (62, .cols (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))) (.cols .cell .cell)),
  (63, .cols .cell .cell), (64, .cols .cell (.cols .cell .cell)), (65, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols .cell (.cols .cell
  .cell))), (66, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell), (67, .cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell), (68,
  .cols (.cols .cell (.cols .cell .cell)) .cell)], [(16637683, 1180823450, 64), (16644129, 1182292249, 64), (16680994, 1189971899, 61), (16697887,
  1194244677, 60), (16711084, 1199270581, 60), (16722837, 1203366602, 58), (16730577, 1207746143, 57)])]

theorem laneH_9Sweep : slices ⟨90, 805, 481, 251, 16, 24, 935, byLoss 142⟩ (poles 90 16) (bulk 90 8 10) (slow 90 35 10) 7 14 16 7 32767 0 0 16515072
  18 16777216 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(15, 4),
  (14, 4), (13, 4), (12, 4), (11, 4), (10, 4), (9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] laneH_9Cuts 0 1 =
  true :=
  by decide +kernel

theorem laneH_9Table : hardAll true 63 (8388608) [] = true :=
  by decide +kernel

theorem laneH_9Codes0 : codesOn true 63 (8388608) 0 7 laneH_9Cuts = true :=
  by decide +kernel

theorem laneH_9Codes : codes true 63 (8388608) laneH_9Cuts = true :=
  codes_all (n := 7) laneH_9Codes0 (by decide +kernel)

def lane0_0Cuts : Marks := [([(2, .cols .cell (.cols .cell .cell)), (3, .cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell))), (4, .cols (.cols .cell .cell) (.cols (.cols
  .cell (.cols .cell (.cols (.cols .cell .cell) .cell))) (.cols .cell .cell))), (5, .cols (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols .cell
  .cell)), (6, .cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))), (7, .cols .cell (.cols .cell .cell)), (9, .cols .cell .cell), (10, .cols
  .cell .cell), (11, .cols .cell .cell), (12, .cols (.cols .cell .cell) .cell), (13, .cols (.cols (.cols (.cols (.cols (.cols .cell (.cols .cell
  .cell)) .cell) .cell) .cell) .cell) .cell), (14, .cols .cell (.cols .cell .cell)), (15, .cols .cell .cell), (17, .cols (.cols .cell .cell) .cell),
  (19, .cols .cell .cell), (20, .cols .cell .cell), (22, .cols .cell .cell), (61, .cols .cell .cell)], [(50860, 1188334741, 10), (55992, 1185898533,
  10), (194011, 1156187460, 3), (224720, 1152287754, 2), (227089, 1152050829, 2), (228535, 1151909820, 2), (247768, 1150262795, 1)])]

theorem lane0_0Sweep : slices ⟨90, 528, 481, 251, 16, 23, 658, byLoss 142⟩ (poles 90 16) (bulk 90 9 10) (slow 90 24 9) 6 14 16 6 32767 0 1 1 18 262144
  [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(0, 6), (1, 4), (2,
  4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (12, 4), (13, 4), (14, 4), (15, 4), (0, 1)] [] lane0_0Cuts 0 1 = true :=
  by decide +kernel

theorem lane0_0Table : hardAll true 64 (0) [] = true :=
  by decide +kernel

theorem lane0_0Codes0 : codesOn true 64 (0) 0 7 lane0_0Cuts = true :=
  by decide +kernel

theorem lane0_0Codes : codes true 64 (0) lane0_0Cuts = true :=
  codes_all (n := 7) lane0_0Codes0 (by decide +kernel)

end AsIf.Trigamma
