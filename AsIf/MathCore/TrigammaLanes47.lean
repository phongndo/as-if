import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 47, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane7_2Cuts : Marks := [([(2, .cols .cell .cell), (3, .cols (.cols .cell .cell) .cell), (4, .cols .cell (.cols .cell .cell)), (5, .cols .cell (.cols .cell .cell)), (6, .cols
  .cell .cell), (7, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols .cell .cell), (16, .cols (.cols .cell .cell) .cell), (17, .cols .cell
  .cell), (21, .cols .cell .cell), (33, .cols .cell .cell)], [(2691522, 1129522266, 4)])]

theorem lane7_2Sweep : slices ⟨90, 266, 551, 286, 16, 16, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 9 16 14 984063 4 128 1 13
  8192 [(4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7,
  4), (8, 4), (9, 4), (10, 4), (0, 1)] [] lane7_2Cuts 2 3 = true :=
  by decide +kernel

theorem lane7_2Table : hardAll true 71 (0) [] = true :=
  by decide +kernel

theorem lane7_2Codes0 : codesOn true 71 (0) 0 1 lane7_2Cuts = true :=
  by decide +kernel

theorem lane7_2Codes : codes true 71 (0) lane7_2Cuts = true :=
  codes_all (n := 1) lane7_2Codes0 (by decide +kernel)

def lane7_3Cuts : Marks := [([(5, .cols .cell .cell), (9, .cols .cell (.cols .cell .cell)), (13, .cols .cell (.cols .cell .cell)), (17, .cols .cell .cell), (25, .cols .cell
  .cell)], [])]

theorem lane7_3Sweep : slices ⟨90, 266, 551, 286, 16, 16, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 10 16 14 984063 4 128 1 13
  8192 [(4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6,
  4), (7, 4), (8, 4), (9, 4), (10, 4), (0, 1)] [] lane7_3Cuts 3 4 = true :=
  by decide +kernel

theorem lane7_3Table : hardAll true 71 (0) [] = true :=
  by decide +kernel

theorem lane7_3Codes0 : codesOn true 71 (0) 0 0 lane7_3Cuts = true :=
  by decide +kernel

theorem lane7_3Codes : codes true 71 (0) lane7_3Cuts = true :=
  codes_all (n := 0) lane7_3Codes0 (by decide +kernel)

def lane7_4Cuts : Marks := [([(2, .cols .cell .cell), (3, .cols .cell .cell), (4, .cols .cell .cell), (5, .cols .cell .cell), (6, .cols .cell (.cols .cell .cell)), (8, .cols
  .cell .cell), (9, .cols .cell .cell), (10, .cols .cell .cell), (12, .cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))), (13, .cols (.cols
  .cell .cell) .cell), (16, .cols (.cols .cell .cell) .cell), (17, .cols .cell .cell), (21, .cols .cell .cell), (24, .cols (.cols .cell .cell)
  .cell)], [(5117837, 1123221556, 3)])]

theorem lane7_4Sweep : slices ⟨90, 266, 551, 286, 16, 16, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 9 16 14 984063 4 128 1 13
  8192 [(4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7,
  4), (8, 4), (9, 4), (10, 4), (0, 1)] [] lane7_4Cuts 4 5 = true :=
  by decide +kernel

theorem lane7_4Table : hardAll true 71 (0) [] = true :=
  by decide +kernel

theorem lane7_4Codes0 : codesOn true 71 (0) 0 1 lane7_4Cuts = true :=
  by decide +kernel

theorem lane7_4Codes : codes true 71 (0) lane7_4Cuts = true :=
  codes_all (n := 1) lane7_4Codes0 (by decide +kernel)

def lane7_5Cuts : Marks := [([(2, .cols (.cols .cell (.cols .cell .cell)) .cell), (5, .cols (.cols .cell (.cols .cell .cell)) .cell), (8, .cols (.cols .cell .cell) .cell), (9,
  .cols .cell .cell), (12, .cols (.cols .cell .cell) .cell), (13, .cols .cell .cell), (14, .cols .cell (.cols .cell (.cols .cell .cell))), (17, .cols
  .cell .cell), (25, .cols .cell .cell)], [(5308795, 1189715963, 19), (5310297, 1150821897, 9)])]

theorem lane7_5Sweep : slices ⟨90, 266, 551, 286, 16, 16, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 10 16 14 984063 4 128 1 13
  8192 [(4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6,
  4), (7, 4), (8, 4), (9, 4), (10, 4), (0, 1)] [6031736] lane7_5Cuts 5 6 = true :=
  by decide +kernel

theorem lane7_5Table : hardAll true 71 (0) [6031736] = true :=
  by decide +kernel

theorem lane7_5Codes0 : codesOn true 71 (0) 0 2 lane7_5Cuts = true :=
  by decide +kernel

theorem lane7_5Codes : codes true 71 (0) lane7_5Cuts = true :=
  codes_all (n := 2) lane7_5Codes0 (by decide +kernel)

def lane7_6Cuts : Marks := [([(4, .cols .cell .cell), (5, .cols .cell (.cols .cell .cell)), (7, .cols .cell .cell), (8, .cols .cell (.cols .cell .cell)), (9, .cols .cell .cell),
  (11, .cols .cell .cell), (13, .cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell) .cell), (17, .cols .cell .cell), (21, .cols .cell
  .cell), (29, .cols .cell .cell)], [(6357260, 1198102985, 20)])]

theorem lane7_6Sweep : slices ⟨90, 266, 551, 286, 16, 16, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 10 16 14 984063 4 128 1 13
  8192 [(4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6,
  4), (7, 4), (8, 4), (9, 4), (10, 4), (0, 1)] [] lane7_6Cuts 6 7 = true :=
  by decide +kernel

theorem lane7_6Table : hardAll true 71 (0) [] = true :=
  by decide +kernel

theorem lane7_6Codes0 : codesOn true 71 (0) 0 1 lane7_6Cuts = true :=
  by decide +kernel

theorem lane7_6Codes : codes true 71 (0) lane7_6Cuts = true :=
  codes_all (n := 1) lane7_6Codes0 (by decide +kernel)

def lane7_7Cuts : Marks := [([(4, .cols .cell (.cols (.cols .cell .cell) .cell)), (5, .cols (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) .cell) .cell),
  (8, .cols .cell .cell), (9, .cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)), (10, .cols .cell .cell), (12, .cols (.cols .cell .cell)
  .cell), (13, .cols .cell .cell), (15, .cols .cell .cell), (21, .cols .cell .cell)], [(7803372, 1129274201, 4)])]

theorem lane7_7Sweep : slices ⟨90, 266, 551, 286, 16, 16, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 10 16 14 984063 4 128 1 13
  8192 [(4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6,
  4), (7, 4), (8, 4), (9, 4), (10, 4), (0, 1)] [] lane7_7Cuts 7 8 = true :=
  by decide +kernel

theorem lane7_7Table : hardAll true 71 (0) [] = true :=
  by decide +kernel

theorem lane7_7Codes0 : codesOn true 71 (0) 0 1 lane7_7Cuts = true :=
  by decide +kernel

theorem lane7_7Codes : codes true 71 (0) lane7_7Cuts = true :=
  codes_all (n := 1) lane7_7Codes0 (by decide +kernel)

end AsIf.Trigamma
