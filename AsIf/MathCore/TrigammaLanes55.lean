import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 55, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane8_0Cuts : Marks := [([(2, .cols .cell .cell), (4, .cols .cell .cell), (5, .cols (.cols .cell (.cols .cell .cell)) .cell), (7, .cols (.cols .cell .cell) .cell), (9, .cols
  (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell) .cell) .cell), (13, .cols .cell .cell), (17, .cols (.cols .cell (.cols .cell
  .cell)) .cell), (21, .cols .cell .cell)], [(166816, 1123624810, 3)])]

theorem lane8_0Sweep : slices ⟨90, 266, 551, 286, 16, 15, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 9 16 14 1016319 5 256 1 12
  4096 [(5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7,
  4), (8, 4), (9, 4), (0, 1)] [] lane8_0Cuts 0 1 = true :=
  by decide +kernel

theorem lane8_0Table : hardAll true 72 (0) [] = true :=
  by decide +kernel

theorem lane8_0Codes0 : codesOn true 72 (0) 0 1 lane8_0Cuts = true :=
  by decide +kernel

theorem lane8_0Codes : codes true 72 (0) lane8_0Cuts = true :=
  codes_all (n := 1) lane8_0Codes0 (by decide +kernel)

def lane8_1Cuts : Marks := [([(2, .cols .cell .cell), (3, .cols .cell .cell), (4, .cols .cell (.cols .cell .cell)), (5, .cols .cell (.cols .cell .cell)), (8, .cols .cell .cell),
  (9, .cols .cell (.cols .cell .cell)), (11, .cols .cell .cell), (12, .cols .cell .cell), (13, .cols .cell (.cols .cell .cell)), (17, .cols .cell
  .cell), (18, .cols .cell (.cols .cell .cell)), (20, .cols .cell .cell), (22, .cols .cell .cell), (25, .cols .cell .cell)], [(1278624, 1158991924,
  11), (1410337, 1142720565, 7), (1509932, 1126280588, 3), (1510275, 1123939024, 3), (2067959, 1118749164, 2)])]

theorem lane8_1Sweep : slices ⟨90, 266, 551, 286, 16, 15, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 8 16 14 1016319 5 256 1 12
  4096 [(5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8,
  4), (9, 4), (0, 1)] [] lane8_1Cuts 1 2 = true :=
  by decide +kernel

theorem lane8_1Table : hardAll true 72 (0) [] = true :=
  by decide +kernel

theorem lane8_1Codes0 : codesOn true 72 (0) 0 5 lane8_1Cuts = true :=
  by decide +kernel

theorem lane8_1Codes : codes true 72 (0) lane8_1Cuts = true :=
  codes_all (n := 5) lane8_1Codes0 (by decide +kernel)

def lane8_2Cuts : Marks := [([(2, .cols .cell .cell), (3, .cols (.cols .cell .cell) .cell), (4, .cols .cell (.cols .cell .cell)), (5, .cols .cell .cell), (6, .cols .cell (.cols
  .cell .cell)), (9, .cols .cell .cell), (12, .cols (.cols .cell .cell) .cell), (13, .cols .cell .cell), (15, .cols .cell .cell), (16, .cols (.cols
  .cell .cell) .cell), (17, .cols .cell (.cols .cell .cell)), (18, .cols .cell .cell), (25, .cols .cell .cell)], [(2983076, 1144980920, 8), (3113734,
  1155560411, 10)])]

theorem lane8_2Sweep : slices ⟨90, 266, 551, 286, 16, 15, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 8 16 14 1016319 5 256 1 12
  4096 [(5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8,
  4), (9, 4), (0, 1)] [] lane8_2Cuts 2 3 = true :=
  by decide +kernel

theorem lane8_2Table : hardAll true 72 (0) [] = true :=
  by decide +kernel

theorem lane8_2Codes0 : codesOn true 72 (0) 0 2 lane8_2Cuts = true :=
  by decide +kernel

theorem lane8_2Codes : codes true 72 (0) lane8_2Cuts = true :=
  codes_all (n := 2) lane8_2Codes0 (by decide +kernel)

def lane8_3Cuts : Marks := [([(2, .cols .cell .cell), (3, .cols .cell (.cols .cell .cell)), (4, .cols .cell .cell), (5, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols
  .cell .cell), (10, .cols .cell .cell), (11, .cols .cell .cell), (12, .cols .cell (.cols (.cols .cell .cell) .cell)), (13, .cols .cell .cell), (14,
  .cols .cell .cell), (17, .cols .cell .cell)], [(3671390, 1141834632, 7)])]

theorem lane8_3Sweep : slices ⟨90, 266, 551, 286, 16, 15, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 8 16 14 1016319 5 256 1 12
  4096 [(5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8,
  4), (9, 4), (0, 1)] [] lane8_3Cuts 3 4 = true :=
  by decide +kernel

theorem lane8_3Table : hardAll true 72 (0) [] = true :=
  by decide +kernel

theorem lane8_3Codes0 : codesOn true 72 (0) 0 1 lane8_3Cuts = true :=
  by decide +kernel

theorem lane8_3Codes : codes true 72 (0) lane8_3Cuts = true :=
  codes_all (n := 1) lane8_3Codes0 (by decide +kernel)

def lane8_4Cuts : Marks := [([(3, .cols .cell .cell), (4, .cols .cell .cell), (5, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols .cell .cell), (11, .cols (.cols .cell
  .cell) .cell), (12, .cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))), (13, .cols (.cols .cell (.cols .cell .cell)) .cell), (26, .cols
  .cell .cell)], [(4261233, 1141582171, 7), (4359414, 1143423276, 8), (4359982, 1134596852, 5), (4456885, 1169149719, 14), (4490037, 1153927440, 10),
  (4882917, 1166983234, 13), (4948004, 1229604284, 28)])]

theorem lane8_4Sweep : slices ⟨90, 266, 551, 286, 16, 15, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 9 16 14 1016319 5 256 1 12
  4096 [(5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7,
  4), (8, 4), (9, 4), (0, 1)] [] lane8_4Cuts 4 5 = true :=
  by decide +kernel

theorem lane8_4Table : hardAll true 72 (0) [] = true :=
  by decide +kernel

theorem lane8_4Codes0 : codesOn true 72 (0) 0 7 lane8_4Cuts = true :=
  by decide +kernel

theorem lane8_4Codes : codes true 72 (0) lane8_4Cuts = true :=
  codes_all (n := 7) lane8_4Codes0 (by decide +kernel)

def lane8_5Cuts : Marks := [([(2, .cols .cell .cell), (3, .cols .cell .cell), (4, .cols .cell (.cols .cell .cell)), (5, .cols .cell .cell), (9, .cols (.cols .cell (.cols .cell
  .cell)) (.cols .cell .cell)), (12, .cols .cell (.cols (.cols .cell .cell) .cell)), (13, .cols (.cols (.cols .cell (.cols (.cols .cell (.cols .cell
  .cell)) .cell)) .cell) .cell), (17, .cols .cell .cell), (18, .cols .cell (.cols .cell .cell))], [(6259411, 1157666402, 11)])]

theorem lane8_5Sweep : slices ⟨90, 266, 551, 286, 16, 15, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 8 16 14 1016319 5 256 1 12
  4096 [(5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8,
  4), (9, 4), (0, 1)] [] lane8_5Cuts 5 6 = true :=
  by decide +kernel

theorem lane8_5Table : hardAll true 72 (0) [] = true :=
  by decide +kernel

theorem lane8_5Codes0 : codesOn true 72 (0) 0 1 lane8_5Cuts = true :=
  by decide +kernel

theorem lane8_5Codes : codes true 72 (0) lane8_5Cuts = true :=
  codes_all (n := 1) lane8_5Codes0 (by decide +kernel)

end AsIf.Trigamma
