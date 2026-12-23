import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 11, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane2_0Cuts : Marks := [([(4, .cols .cell (.cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))) .cell)), (5, .cols .cell (.cols .cell .cell)),
  (6, .cols .cell .cell), (7, .cols (.cols .cell .cell) .cell), (8, .cols .cell .cell), (9, .cols (.cols (.cols (.cols .cell (.cols .cell .cell))
  .cell) .cell) (.cols .cell .cell)), (11, .cols .cell .cell), (12, .cols (.cols .cell .cell) .cell), (13, .cols .cell .cell), (14, .cols .cell
  .cell), (16, .cols .cell (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell)), (17, .cols .cell .cell), (19, .cols (.cols .cell .cell)
  .cell), (21, .cols .cell .cell), (37, .cols .cell .cell)], [(11923, 1190246819, 19), (14694, 1184835860, 17), (23092, 1174465376, 15), (35033,
  1163929815, 12), (51224, 1154606886, 10), (62167, 1150198332, 9), (65657, 1149227920, 8), (97253, 1139411704, 7), (143411, 1129902594, 4), (147014,
  1129224194, 4), (243064, 1117468132, 1)])]

theorem lane2_0Sweep : slices ⟨90, 320, 481, 251, 16, 21, 450, byLoss 142⟩ (poles 90 16) (bulk 90 14 10) (slow 90 16 6) 6 15 16 6 32767 0 4 1 18
  262144 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (0, 15)] [(0,
  6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (12, 4), (13, 4), (14, 4), (15, 4), (0, 1)] []
  lane2_0Cuts 0 1 = true :=
  by decide +kernel

theorem lane2_0Table : hardAll true 66 (0) [] = true :=
  by decide +kernel

theorem lane2_0Codes0 : codesOn true 66 (0) 0 11 lane2_0Cuts = true :=
  by decide +kernel

theorem lane2_0Codes : codes true 66 (0) lane2_0Cuts = true :=
  codes_all (n := 11) lane2_0Codes0 (by decide +kernel)

def lane2_1Cuts : Marks := [([(2, .cols .cell .cell), (3, .cols .cell (.cols (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)) .cell)), (4, .cols .cell .cell), (5,
  .cols (.cols .cell .cell) (.cols .cell .cell)), (6, .cols .cell (.cols .cell .cell)), (7, .cols (.cols .cell .cell) .cell), (8, .cols (.cols .cell
  .cell) .cell), (9, .cols .cell .cell), (11, .cols .cell .cell), (13, .cols (.cols .cell (.cols .cell .cell)) .cell), (14, .cols .cell .cell), (15,
  .cols .cell .cell), (16, .cols .cell (.cols (.cols .cell .cell) .cell)), (17, .cols .cell .cell), (21, .cols .cell .cell), (26, .cols .cell (.cols
  .cell .cell))], [(2104285, 1202247070, 22), (2106642, 1195296174, 20), (2126441, 1168134066, 13), (2261311, 1126587112, 3)])]

theorem lane2_1Sweep : slices ⟨90, 320, 481, 251, 16, 21, 450, byLoss 142⟩ (poles 90 16) (bulk 90 14 10) (slow 90 16 6) 6 14 16 6 32767 0 4 1 18
  262144 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(0, 6), (1,
  4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (12, 4), (13, 4), (14, 4), (15, 4), (0, 1)] [] lane2_1Cuts 1 2
  = true :=
  by decide +kernel

theorem lane2_1Table : hardAll true 66 (0) [] = true :=
  by decide +kernel

theorem lane2_1Codes0 : codesOn true 66 (0) 0 4 lane2_1Cuts = true :=
  by decide +kernel

theorem lane2_1Codes : codes true 66 (0) lane2_1Cuts = true :=
  codes_all (n := 4) lane2_1Codes0 (by decide +kernel)

def lane2_2Cuts : Marks := [([(2, .cols .cell .cell), (3, .cols .cell .cell), (4, .cols (.cols .cell .cell) .cell), (5, .cols .cell .cell), (6, .cols .cell (.cols .cell .cell)),
  (7, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols .cell (.cols .cell .cell)), (10, .cols .cell (.cols .cell .cell)), (12, .cols .cell (.cols
  (.cols .cell .cell) .cell)), (13, .cols .cell .cell), (15, .cols .cell .cell), (17, .cols .cell .cell), (21, .cols .cell .cell), (23, .cols .cell
  .cell), (24, .cols .cell .cell), (25, .cols .cell .cell)], [(4349283, 1127893217, 4), (4371384, 1125085406, 3), (4409466, 1120168747, 2)])]

theorem lane2_2Sweep : slices ⟨90, 320, 481, 251, 16, 21, 450, byLoss 142⟩ (poles 90 16) (bulk 90 14 10) (slow 90 16 6) 6 14 16 6 32767 0 4 1 18
  262144 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(0, 6), (1,
  4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (12, 4), (13, 4), (14, 4), (15, 4), (0, 1)] [] lane2_2Cuts 2 3
  = true :=
  by decide +kernel

theorem lane2_2Table : hardAll true 66 (0) [] = true :=
  by decide +kernel

theorem lane2_2Codes0 : codesOn true 66 (0) 0 3 lane2_2Cuts = true :=
  by decide +kernel

theorem lane2_2Codes : codes true 66 (0) lane2_2Cuts = true :=
  codes_all (n := 3) lane2_2Codes0 (by decide +kernel)

end AsIf.Trigamma
