import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 24, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane4_2Cuts : Marks := [([(5, .cols .cell .cell), (6, .cols .cell (.cols .cell .cell)), (7, .cols (.cols .cell .cell) .cell), (8, .cols (.cols .cell .cell) .cell), (9, .cols
  .cell .cell), (11, .cols .cell .cell), (12, .cols .cell .cell), (13, .cols .cell .cell), (17, .cols .cell .cell), (21, .cols .cell .cell), (24,
  .cols (.cols .cell .cell) .cell)], [(2097505, 1241949082, 31), (2669909, 1123065107, 3)])]

theorem lane4_2Sweep : slices ⟨90, 247, 511, 266, 16, 19, 377, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 13 0) 13 13 16 13 532479 1 16 1 16
  65536 [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13)] [(0, 6), (1, 4), (2, 4),
  (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (12, 4), (13, 4), (0, 1)] [] lane4_2Cuts 2 3 = true :=
  by decide +kernel

theorem lane4_2Table : hardAll true 68 (0) [] = true :=
  by decide +kernel

theorem lane4_2Codes0 : codesOn true 68 (0) 0 2 lane4_2Cuts = true :=
  by decide +kernel

theorem lane4_2Codes : codes true 68 (0) lane4_2Cuts = true :=
  codes_all (n := 2) lane4_2Codes0 (by decide +kernel)

def lane4_3Cuts : Marks := [([(4, .cols .cell .cell), (5, .cols .cell .cell), (6, .cols .cell (.cols .cell .cell)), (8, .cols (.cols .cell .cell) .cell), (9, .cols (.cols .cell
  (.cols .cell .cell)) .cell), (13, .cols .cell .cell), (15, .cols .cell .cell), (17, .cols .cell .cell), (18, .cols .cell .cell), (19, .cols .cell
  .cell), (21, .cols .cell (.cols .cell .cell)), (29, .cols .cell .cell)], [(3170833, 1138471531, 6), (3185923, 1127050112, 4), (3190448, 1124908446,
  3), (3682134, 1156211758, 11), (3715765, 1124508065, 3)])]

theorem lane4_3Sweep : slices ⟨90, 247, 511, 266, 16, 19, 377, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 13 0) 13 13 16 13 532479 1 16 1 16
  65536 [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13)] [(0, 6), (1, 4), (2, 4),
  (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (12, 4), (13, 4), (0, 1)] [] lane4_3Cuts 3 4 = true :=
  by decide +kernel

theorem lane4_3Table : hardAll true 68 (0) [] = true :=
  by decide +kernel

theorem lane4_3Codes0 : codesOn true 68 (0) 0 5 lane4_3Cuts = true :=
  by decide +kernel

theorem lane4_3Codes : codes true 68 (0) lane4_3Cuts = true :=
  codes_all (n := 5) lane4_3Codes0 (by decide +kernel)

def lane4_4Cuts : Marks := [([(3, .cols .cell .cell), (4, .cols .cell .cell), (5, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols (.cols .cell .cell) .cell), (11, .cols
  .cell .cell), (12, .cols .cell .cell), (13, .cols .cell (.cols .cell .cell)), (17, .cols .cell .cell), (25, .cols .cell .cell)], [(4730958,
  1155602889, 10), (4754211, 1130098838, 4)])]

theorem lane4_4Sweep : slices ⟨90, 247, 511, 266, 16, 19, 377, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 13 0) 13 13 16 13 532479 1 16 1 16
  65536 [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13)] [(0, 6), (1, 4), (2, 4),
  (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (12, 4), (13, 4), (0, 1)] [4757107] lane4_4Cuts 4 5 = true :=
  by decide +kernel

theorem lane4_4Table : hardAll true 68 (0) [4757107] = true :=
  by decide +kernel

theorem lane4_4Codes0 : codesOn true 68 (0) 0 2 lane4_4Cuts = true :=
  by decide +kernel

theorem lane4_4Codes : codes true 68 (0) lane4_4Cuts = true :=
  codes_all (n := 2) lane4_4Codes0 (by decide +kernel)

def lane4_5Cuts : Marks := [([(5, .cols .cell .cell), (7, .cols (.cols (.cols .cell .cell) .cell) .cell), (8, .cols .cell .cell), (9, .cols .cell .cell), (10, .cols .cell
  .cell), (11, .cols .cell .cell), (13, .cols .cell .cell), (15, .cols .cell .cell), (16, .cols .cell .cell)], [(5783229, 1149606795, 9), (5797586,
  1133915637, 5)])]

theorem lane4_5Sweep : slices ⟨90, 247, 511, 266, 16, 19, 377, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 13 0) 13 13 16 13 532479 1 16 1 16
  65536 [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13)] [(0, 6), (1, 4), (2, 4),
  (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (12, 4), (13, 4), (0, 1)] [] lane4_5Cuts 5 6 = true :=
  by decide +kernel

theorem lane4_5Table : hardAll true 68 (0) [] = true :=
  by decide +kernel

theorem lane4_5Codes0 : codesOn true 68 (0) 0 2 lane4_5Cuts = true :=
  by decide +kernel

theorem lane4_5Codes : codes true 68 (0) lane4_5Cuts = true :=
  codes_all (n := 2) lane4_5Codes0 (by decide +kernel)

def lane4_6Cuts : Marks := [([(4, .cols .cell .cell), (5, .cols .cell (.cols .cell .cell)), (8, .cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell)), (9, .cols .cell
  .cell), (12, .cols .cell (.cols (.cols .cell .cell) .cell)), (17, .cols .cell .cell), (23, .cols .cell .cell)], [])]

theorem lane4_6Sweep : slices ⟨90, 247, 511, 266, 16, 19, 377, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 13 0) 13 13 16 13 532479 1 16 1 16
  65536 [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13)] [(0, 6), (1, 4), (2, 4),
  (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (12, 4), (13, 4), (0, 1)] [] lane4_6Cuts 6 7 = true :=
  by decide +kernel

theorem lane4_6Table : hardAll true 68 (0) [] = true :=
  by decide +kernel

theorem lane4_6Codes0 : codesOn true 68 (0) 0 0 lane4_6Cuts = true :=
  by decide +kernel

theorem lane4_6Codes : codes true 68 (0) lane4_6Cuts = true :=
  codes_all (n := 0) lane4_6Codes0 (by decide +kernel)

def lane4_7Cuts : Marks := [([(2, .cols .cell .cell), (5, .cols .cell .cell), (6, .cols .cell (.cols .cell .cell)), (7, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols
  .cell .cell), (15, .cols (.cols .cell .cell) .cell), (21, .cols .cell .cell)], [(7874637, 1159830393, 11)])]

theorem lane4_7Sweep : slices ⟨90, 247, 511, 266, 16, 19, 377, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 13 0) 13 13 16 13 532479 1 16 1 16
  65536 [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13)] [(0, 6), (1, 4), (2, 4),
  (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (12, 4), (13, 4), (0, 1)] [7897231] lane4_7Cuts 7 8 = true :=
  by decide +kernel

theorem lane4_7Table : hardAll true 68 (0) [7897231] = true :=
  by decide +kernel

theorem lane4_7Codes0 : codesOn true 68 (0) 0 1 lane4_7Cuts = true :=
  by decide +kernel

theorem lane4_7Codes : codes true 68 (0) lane4_7Cuts = true :=
  codes_all (n := 1) lane4_7Codes0 (by decide +kernel)

end AsIf.Trigamma
