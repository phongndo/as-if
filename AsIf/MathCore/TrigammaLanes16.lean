import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 16, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane2_15Cuts : Marks := [([(50, .cols .cell (.cols (.cols .cell .cell) .cell)), (53, .cols (.cols .cell .cell) .cell), (54, .cols .cell .cell), (56, .cols (.cols (.cols .cell
  .cell) .cell) .cell), (57, .cols .cell .cell), (59, .cols .cell .cell), (60, .cols (.cols .cell (.cols .cell .cell)) .cell), (61, .cols .cell
  .cell), (63, .cols .cell .cell), (64, .cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) (.cols .cell .cell)), (65, .cols .cell
  (.cols .cell .cell)), (66, .cols .cell (.cols (.cols .cell .cell) .cell)), (67, .cols .cell .cell), (68, .cols .cell .cell)], [(8168629, 1119634021,
  66), (8200527, 1124014791, 65), (8235209, 1128143829, 64), (8240897, 1129105174, 64), (8297975, 1141286415, 61), (8349185, 1160843285, 56)])]

theorem lane2_15Sweep : slices ⟨90, 320, 481, 251, 16, 21, 450, byLoss 142⟩ (poles 90 16) (bulk 90 14 10) (slow 90 16 6) 6 14 16 6 32767 0 4 1835008
  18 2097152 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(15, 4),
  (14, 4), (13, 4), (12, 4), (11, 4), (10, 4), (9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane2_15Cuts 3 4 =
  true :=
  by decide +kernel

theorem lane2_15Table : hardAll true 66 (0) [] = true :=
  by decide +kernel

theorem lane2_15Codes0 : codesOn true 66 (0) 0 6 lane2_15Cuts = true :=
  by decide +kernel

theorem lane2_15Codes : codes true 66 (0) lane2_15Cuts = true :=
  codes_all (n := 6) lane2_15Codes0 (by decide +kernel)

def lane3_0Cuts : Marks := [([(2, .cols (.cols (.cols .cell .cell) .cell) .cell), (4, .cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))), (5, .cols .cell .cell), (8,
  .cols .cell (.cols (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)) .cell)), (9, .cols .cell .cell), (12, .cols (.cols .cell .cell)
  (.cols (.cols .cell .cell) .cell)), (13, .cols .cell .cell), (17, .cols .cell .cell), (20, .cols .cell (.cols (.cols .cell (.cols .cell (.cols
  (.cols .cell .cell) .cell))) .cell)), (37, .cols .cell .cell)], [(17870, 1163355271, 12), (20630, 1159834145, 11), (49488, 1138889184, 6), (111938,
  1119223634, 2)]),
  ([(2, .cols .cell .cell), (3, .cols .cell .cell), (4, .cols .cell (.cols .cell .cell)), (5, .cols .cell .cell), (8, .cols .cell (.cols .cell (.cols
  (.cols .cell .cell) .cell))), (9, .cols .cell (.cols .cell .cell)), (11, .cols (.cols (.cols .cell .cell) .cell) .cell), (12, .cols (.cols .cell
  .cell) .cell), (13, .cols .cell .cell), (15, .cols .cell .cell), (17, .cols .cell .cell), (19, .cols (.cols .cell .cell) .cell), (21, .cols .cell
  .cell)], [(1053068, 1196744096, 20), (1067877, 1161341622, 12)])]

theorem lane3_0Sweep : slices ⟨90, 247, 451, 236, 16, 20, 377, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 13 2) 5 14 16 5 16383 0 8 1 17
  131072 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(0, 6), (1,
  4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (12, 4), (13, 4), (14, 4), (0, 1)] [] lane3_0Cuts 0 2 = true :=
  by decide +kernel

theorem lane3_0Table : hardAll true 67 (0) [] = true :=
  by decide +kernel

theorem lane3_0Codes0 : codesOn true 67 (0) 0 6 lane3_0Cuts = true :=
  by decide +kernel

theorem lane3_0Codes : codes true 67 (0) lane3_0Cuts = true :=
  codes_all (n := 6) lane3_0Codes0 (by decide +kernel)

def lane3_1Cuts : Marks := [([(2, .cols .cell .cell), (3, .cols .cell .cell), (4, .cols .cell .cell), (5, .cols .cell .cell), (7, .cols .cell .cell), (9, .cols .cell .cell),
  (12, .cols .cell (.cols .cell (.cols .cell .cell))), (17, .cols .cell .cell), (25, .cols .cell (.cols .cell .cell)), (36, .cols .cell (.cols .cell
  (.cols (.cols .cell .cell) .cell)))], [(2097929, 1239306398, 30), (2123106, 1154248425, 10), (2172183, 1128696126, 4)]),
  ([(2, .cols .cell .cell), (4, .cols .cell .cell), (5, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols .cell (.cols .cell .cell)), (10, .cols
  .cell (.cols .cell (.cols .cell .cell))), (11, .cols .cell .cell), (13, .cols .cell .cell), (15, .cols (.cols .cell .cell) .cell), (16, .cols .cell
  (.cols .cell (.cols (.cols .cell .cell) .cell))), (17, .cols .cell .cell), (23, .cols .cell .cell)], [(3148096, 1212120359, 24), (3179482,
  1148326033, 8), (3181877, 1146300337, 8), (3270251, 1117022636, 1)])]

theorem lane3_1Sweep : slices ⟨90, 247, 451, 236, 16, 20, 377, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 13 2) 5 14 16 5 16383 0 8 1 17
  131072 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(0, 6), (1,
  4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (12, 4), (13, 4), (14, 4), (0, 1)] [] lane3_1Cuts 2 4 = true :=
  by decide +kernel

theorem lane3_1Table : hardAll true 67 (0) [] = true :=
  by decide +kernel

theorem lane3_1Codes0 : codesOn true 67 (0) 0 7 lane3_1Cuts = true :=
  by decide +kernel

theorem lane3_1Codes : codes true 67 (0) lane3_1Cuts = true :=
  codes_all (n := 7) lane3_1Codes0 (by decide +kernel)

end AsIf.Trigamma
