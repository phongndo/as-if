import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 30, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane4_26Cuts : Marks := [([(41, .cols .cell .cell), (42, .cols .cell .cell), (45, .cols (.cols .cell .cell) .cell), (49, .cols (.cols .cell .cell) .cell), (50, .cols .cell
  (.cols (.cols .cell .cell) .cell)), (51, .cols .cell .cell), (53, .cols .cell .cell), (54, .cols (.cols .cell (.cols (.cols .cell (.cols (.cols
  (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))) .cell) .cell)) .cell)) .cell), (57, .cols .cell .cell), (58, .cols (.cols .cell (.cols
  (.cols .cell (.cols .cell .cell)) .cell)) .cell), (59, .cols .cell .cell), (60, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(6809802,
  1173578839, 45), (7334089, 1173573475, 45)])]

theorem lane4_26Sweep : slices ⟨90, 247, 511, 266, 16, 19, 377, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 13 0) 13 12 16 13 532479 1 16
  458752 16 524288 [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12)] [(13, 4), (12, 4), (11,
  4), (10, 4), (9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane4_26Cuts 6 7 = true :=
  by decide +kernel

theorem lane4_26Table : hardAll true 68 (0) [] = true :=
  by decide +kernel

theorem lane4_26Codes0 : codesOn true 68 (0) 0 2 lane4_26Cuts = true :=
  by decide +kernel

theorem lane4_26Codes : codes true 68 (0) lane4_26Cuts = true :=
  codes_all (n := 2) lane4_26Codes0 (by decide +kernel)

def lane4_27Cuts : Marks := [([(40, .cols .cell (.cols .cell .cell)), (46, .cols .cell .cell), (47, .cols .cell .cell), (49, .cols .cell .cell), (53, .cols .cell .cell), (54,
  .cols (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))) .cell), (55, .cols .cell .cell), (59, .cols .cell .cell)], [(7805909,
  1118293981, 59)])]

theorem lane4_27Sweep : slices ⟨90, 247, 511, 266, 16, 19, 377, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 13 0) 13 13 16 13 532479 1 16
  458752 16 524288 [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13)] [(13, 4), (12,
  4), (11, 4), (10, 4), (9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane4_27Cuts 7 8 = true :=
  by decide +kernel

theorem lane4_27Table : hardAll true 68 (0) [] = true :=
  by decide +kernel

theorem lane4_27Codes0 : codesOn true 68 (0) 0 1 lane4_27Cuts = true :=
  by decide +kernel

theorem lane4_27Codes : codes true 68 (0) lane4_27Cuts = true :=
  codes_all (n := 1) lane4_27Codes0 (by decide +kernel)

def lane5_0Cuts : Marks := [([(2, .cols .cell .cell), (3, .cols .cell .cell), (4, .cols .cell (.cols .cell .cell)), (5, .cols .cell .cell), (6, .cols .cell .cell), (8, .cols
  .cell .cell), (9, .cols .cell .cell), (10, .cols .cell .cell), (11, .cols .cell .cell), (12, .cols .cell (.cols (.cols .cell .cell) (.cols (.cols
  .cell .cell) .cell))), (13, .cols .cell .cell), (24, .cols .cell .cell), (36, .cols .cell .cell)], [(263184, 1199059528, 20), (527312, 1173024853,
  15)])]

theorem lane5_0Sweep : slices ⟨90, 266, 551, 286, 16, 18, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 11 16 14 790527 2 32 1 15
  32768 [(2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4),
  (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (12, 4), (0, 1)] [] lane5_0Cuts 0 1 = true :=
  by decide +kernel

theorem lane5_0Table : hardAll true 69 (0) [] = true :=
  by decide +kernel

theorem lane5_0Codes0 : codesOn true 69 (0) 0 2 lane5_0Cuts = true :=
  by decide +kernel

theorem lane5_0Codes : codes true 69 (0) lane5_0Cuts = true :=
  codes_all (n := 2) lane5_0Codes0 (by decide +kernel)

def lane5_1Cuts : Marks := [([(2, .cols .cell .cell), (5, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols .cell .cell), (10, .cols .cell (.cols .cell .cell)), (11, .cols
  .cell .cell), (13, .cols .cell .cell), (17, .cols .cell .cell), (22, .cols .cell .cell), (35, .cols .cell .cell), (49, .cols .cell .cell)],
  [(1576666, 1167370703, 13)])]

theorem lane5_1Sweep : slices ⟨90, 266, 551, 286, 16, 18, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 12 16 14 790527 2 32 1 15
  32768 [(2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12)] [(0, 6), (1, 4), (2, 4), (3, 4),
  (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (12, 4), (0, 1)] [] lane5_1Cuts 1 2 = true :=
  by decide +kernel

theorem lane5_1Table : hardAll true 69 (0) [] = true :=
  by decide +kernel

theorem lane5_1Codes0 : codesOn true 69 (0) 0 1 lane5_1Cuts = true :=
  by decide +kernel

theorem lane5_1Codes : codes true 69 (0) lane5_1Cuts = true :=
  codes_all (n := 1) lane5_1Codes0 (by decide +kernel)

def lane5_2Cuts : Marks := [([(2, .cols .cell .cell), (3, .cols .cell .cell), (5, .cols (.cols .cell .cell) .cell), (8, .cols .cell .cell), (9, .cols (.cols (.cols (.cols .cell
  (.cols .cell .cell)) .cell) .cell) .cell), (10, .cols .cell .cell), (11, .cols .cell .cell), (12, .cols .cell .cell), (17, .cols .cell .cell), (24,
  .cols .cell (.cols (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))) .cell)), (25, .cols .cell .cell), (49, .cols .cell .cell)],
  [(2120410, 1124227836, 3), (2912502, 1118505951, 1)])]

theorem lane5_2Sweep : slices ⟨90, 266, 551, 286, 16, 18, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 12 16 14 790527 2 32 1 15
  32768 [(2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12)] [(0, 6), (1, 4), (2, 4), (3, 4),
  (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (12, 4), (0, 1)] [] lane5_2Cuts 2 3 = true :=
  by decide +kernel

theorem lane5_2Table : hardAll true 69 (0) [] = true :=
  by decide +kernel

theorem lane5_2Codes0 : codesOn true 69 (0) 0 2 lane5_2Cuts = true :=
  by decide +kernel

theorem lane5_2Codes : codes true 69 (0) lane5_2Cuts = true :=
  codes_all (n := 2) lane5_2Codes0 (by decide +kernel)

end AsIf.Trigamma
