import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 46, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane6_28Cuts : Marks := [([(44, .cols .cell (.cols .cell .cell)), (45, .cols .cell .cell), (48, .cols (.cols (.cols .cell .cell) .cell) .cell), (49, .cols .cell .cell)],
  [(4586505, 1182944831, 35), (4712958, 1141383615, 45), (4835494, 1118951068, 50), (4835981, 1119762881, 50), (4848434, 1177647993, 36)])]

theorem lane6_28Sweep : slices ⟨90, 266, 551, 286, 16, 17, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 11 16 14 919551 3 64
  114688 14 131072 [(3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11)] [(11, 4), (10, 4), (9, 4), (8,
  4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane6_28Cuts 4 5 = true :=
  by decide +kernel

theorem lane6_28Table : hardAll true 70 (0) [] = true :=
  by decide +kernel

theorem lane6_28Codes0 : codesOn true 70 (0) 0 5 lane6_28Cuts = true :=
  by decide +kernel

theorem lane6_28Codes : codes true 70 (0) lane6_28Cuts = true :=
  codes_all (n := 5) lane6_28Codes0 (by decide +kernel)

def lane6_29Cuts : Marks := [([(31, .cols .cell .cell), (33, .cols (.cols .cell .cell) .cell), (41, .cols .cell .cell), (45, .cols (.cols .cell .cell) .cell), (48, .cols (.cols
  .cell .cell) .cell), (49, .cols .cell .cell), (50, .cols .cell (.cols (.cols .cell .cell) .cell)), (52, .cols .cell .cell)], [(5626456, 1128017803,
  48), (6026754, 1160006959, 40), (6277560, 1119397423, 50)])]

theorem lane6_29Sweep : slices ⟨90, 266, 551, 286, 16, 17, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 11 16 14 919551 3 64
  114688 14 131072 [(3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11)] [(11, 4), (10, 4), (9, 4), (8,
  4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane6_29Cuts 5 6 = true :=
  by decide +kernel

theorem lane6_29Table : hardAll true 70 (0) [] = true :=
  by decide +kernel

theorem lane6_29Codes0 : codesOn true 70 (0) 0 3 lane6_29Cuts = true :=
  by decide +kernel

theorem lane6_29Codes : codes true 70 (0) lane6_29Cuts = true :=
  codes_all (n := 3) lane6_29Codes0 (by decide +kernel)

def lane6_30Cuts : Marks := [([(33, .cols (.cols .cell .cell) .cell), (35, .cols .cell .cell), (36, .cols (.cols .cell (.cols .cell .cell)) .cell), (45, .cols .cell (.cols .cell
  (.cols .cell .cell))), (47, .cols .cell (.cols (.cols .cell .cell) .cell)), (49, .cols .cell .cell), (50, .cols (.cols .cell (.cols (.cols .cell
  (.cols .cell .cell)) .cell)) .cell), (51, .cols .cell .cell), (52, .cols .cell .cell)], [(7336233, 1150629111, 43)])]

theorem lane6_30Sweep : slices ⟨90, 266, 551, 286, 16, 17, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 10 16 14 919551 3 64
  114688 14 131072 [(3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10)] [(11, 4), (10, 4), (9, 4), (8, 4), (7,
  4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane6_30Cuts 6 7 = true :=
  by decide +kernel

theorem lane6_30Table : hardAll true 70 (0) [] = true :=
  by decide +kernel

theorem lane6_30Codes0 : codesOn true 70 (0) 0 1 lane6_30Cuts = true :=
  by decide +kernel

theorem lane6_30Codes : codes true 70 (0) lane6_30Cuts = true :=
  codes_all (n := 1) lane6_30Codes0 (by decide +kernel)

def lane6_31Cuts : Marks := [([(22, .cols .cell (.cols .cell .cell)), (23, .cols .cell .cell), (31, .cols .cell .cell), (43, .cols .cell .cell), (44, .cols .cell (.cols .cell
  .cell)), (47, .cols .cell .cell), (52, .cols .cell .cell)], [(7586984, 1117494705, 51), (8113413, 1120955327, 50), (8378860, 1127750979, 48)])]

theorem lane6_31Sweep : slices ⟨90, 266, 551, 286, 16, 17, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 11 16 14 919551 3 64
  114688 14 131072 [(3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11)] [(11, 4), (10, 4), (9, 4), (8,
  4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane6_31Cuts 7 8 = true :=
  by decide +kernel

theorem lane6_31Table : hardAll true 70 (0) [] = true :=
  by decide +kernel

theorem lane6_31Codes0 : codesOn true 70 (0) 0 3 lane6_31Cuts = true :=
  by decide +kernel

theorem lane6_31Codes : codes true 70 (0) lane6_31Cuts = true :=
  codes_all (n := 3) lane6_31Codes0 (by decide +kernel)

def lane7_0Cuts : Marks := [([(2, .cols .cell .cell), (4, .cols .cell .cell), (5, .cols .cell .cell), (8, .cols (.cols .cell .cell) (.cols (.cols .cell (.cols (.cols .cell
  .cell) .cell)) .cell)), (9, .cols .cell .cell), (10, .cols .cell (.cols .cell .cell)), (12, .cols .cell (.cols .cell (.cols .cell .cell))), (13,
  .cols .cell .cell), (14, .cols .cell (.cols .cell .cell)), (15, .cols .cell .cell), (17, .cols .cell .cell), (21, .cols (.cols (.cols .cell .cell)
  .cell) .cell)], [(770, 1172470338, 14), (67099, 1155279906, 10), (400760, 1117629607, 1), (463497, 1128403885, 4), (590680, 1169639080, 14),
  (662784, 1117951620, 1), (724151, 1137464923, 6), (786553, 1217346923, 25), (986165, 1138593051, 6)])]

theorem lane7_0Sweep : slices ⟨90, 266, 551, 286, 16, 16, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 10 16 14 984063 4 128 1 13
  8192 [(4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6,
  4), (7, 4), (8, 4), (9, 4), (10, 4), (0, 1)] [] lane7_0Cuts 0 1 = true :=
  by decide +kernel

theorem lane7_0Table : hardAll true 71 (0) [] = true :=
  by decide +kernel

theorem lane7_0Codes0 : codesOn true 71 (0) 0 9 lane7_0Cuts = true :=
  by decide +kernel

theorem lane7_0Codes : codes true 71 (0) lane7_0Cuts = true :=
  codes_all (n := 9) lane7_0Codes0 (by decide +kernel)

def lane7_1Cuts : Marks := [([(4, .cols .cell .cell), (5, .cols (.cols .cell (.cols .cell .cell)) .cell), (7, .cols (.cols .cell .cell) .cell), (8, .cols .cell .cell), (9, .cols
  .cell .cell), (13, .cols (.cols (.cols .cell .cell) .cell) .cell), (16, .cols .cell .cell), (17, .cols .cell .cell), (19, .cols (.cols .cell .cell)
  .cell), (21, .cols .cell .cell)], [(1381021, 1128299224, 4)])]

theorem lane7_1Sweep : slices ⟨90, 266, 551, 286, 16, 16, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 10 16 14 984063 4 128 1 13
  8192 [(4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6,
  4), (7, 4), (8, 4), (9, 4), (10, 4), (0, 1)] [] lane7_1Cuts 1 2 = true :=
  by decide +kernel

theorem lane7_1Table : hardAll true 71 (0) [] = true :=
  by decide +kernel

theorem lane7_1Codes0 : codesOn true 71 (0) 0 1 lane7_1Cuts = true :=
  by decide +kernel

theorem lane7_1Codes : codes true 71 (0) lane7_1Cuts = true :=
  codes_all (n := 1) lane7_1Codes0 (by decide +kernel)

end AsIf.Trigamma
