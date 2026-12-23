import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 23, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane3_17Cuts : Marks := [([(43, .cols .cell .cell), (55, .cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell), (57, .cols .cell (.cols .cell .cell)), (59, .cols .cell
  .cell), (60, .cols (.cols .cell .cell) (.cols .cell .cell)), (62, .cols .cell (.cols (.cols .cell .cell) .cell)), (63, .cols .cell .cell)],
  [(7212071, 1116533379, 63), (7270654, 1130868596, 60), (7275328, 1132785694, 59), (7328337, 1174098283, 49)]),
  ([(45, .cols .cell .cell), (49, .cols (.cols .cell .cell) .cell), (53, .cols .cell (.cols .cell .cell)), (57, .cols .cell .cell), (59, .cols .cell
  .cell), (62, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell)], [(8330521, 1134857987, 59)])]

theorem lane3_17Sweep : slices ⟨90, 247, 451, 236, 16, 20, 377, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 13 2) 5 14 16 5 16383 0 8 917504 17
  1048576 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(14, 4), (13,
  4), (12, 4), (11, 4), (10, 4), (9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane3_17Cuts 6 8 = true :=
  by decide +kernel

theorem lane3_17Table : hardAll true 67 (0) [] = true :=
  by decide +kernel

theorem lane3_17Codes0 : codesOn true 67 (0) 0 5 lane3_17Cuts = true :=
  by decide +kernel

theorem lane3_17Codes : codes true 67 (0) lane3_17Cuts = true :=
  codes_all (n := 5) lane3_17Codes0 (by decide +kernel)

def lane4_0Cuts : Marks := [([(2, .cols .cell .cell), (4, .cols .cell .cell), (5, .cols (.cols .cell .cell) (.cols .cell .cell)), (8, .cols .cell .cell), (9, .cols .cell .cell),
  (12, .cols .cell (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell)), (13, .cols (.cols .cell .cell) .cell), (17, .cols .cell .cell),
  (19, .cols .cell .cell), (20, .cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))), (23, .cols .cell (.cols .cell (.cols .cell (.cols .cell
  .cell)))), (24, .cols .cell (.cols .cell (.cols .cell .cell))), (29, .cols .cell .cell)], [(5138, 1176682137, 15), (527897, 1185212055, 17),
  (553139, 1135001071, 5), (562698, 1128109480, 4), (575514, 1121458216, 2)])]

theorem lane4_0Sweep : slices ⟨90, 247, 511, 266, 16, 19, 377, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 13 0) 13 13 16 13 532479 1 16 1 16
  65536 [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13)] [(0, 6), (1, 4), (2, 4),
  (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (12, 4), (13, 4), (0, 1)] [] lane4_0Cuts 0 1 = true :=
  by decide +kernel

theorem lane4_0Table : hardAll true 68 (0) [] = true :=
  by decide +kernel

theorem lane4_0Codes0 : codesOn true 68 (0) 0 5 lane4_0Cuts = true :=
  by decide +kernel

theorem lane4_0Codes : codes true 68 (0) lane4_0Cuts = true :=
  codes_all (n := 5) lane4_0Codes0 (by decide +kernel)

def lane4_1Cuts : Marks := [([(2, .cols .cell .cell), (4, .cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)), (5, .cols .cell (.cols .cell .cell)), (9, .cols .cell
  (.cols (.cols .cell .cell) .cell)), (10, .cols .cell (.cols .cell (.cols .cell .cell))), (11, .cols .cell .cell), (13, .cols .cell .cell), (19,
  .cols (.cols .cell (.cols .cell .cell)) .cell), (21, .cols .cell .cell), (25, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(1063947,
  1150407959, 9), (1091129, 1125848316, 3), (1601475, 1135183555, 6)])]

theorem lane4_1Sweep : slices ⟨90, 247, 511, 266, 16, 19, 377, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 13 0) 13 13 16 13 532479 1 16 1 16
  65536 [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13)] [(0, 6), (1, 4), (2, 4),
  (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (12, 4), (13, 4), (0, 1)] [] lane4_1Cuts 1 2 = true :=
  by decide +kernel

theorem lane4_1Table : hardAll true 68 (0) [] = true :=
  by decide +kernel

theorem lane4_1Codes0 : codesOn true 68 (0) 0 3 lane4_1Cuts = true :=
  by decide +kernel

theorem lane4_1Codes : codes true 68 (0) lane4_1Cuts = true :=
  codes_all (n := 3) lane4_1Codes0 (by decide +kernel)

end AsIf.Trigamma
