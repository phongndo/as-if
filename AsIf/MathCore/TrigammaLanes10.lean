import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 10, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane1_9Cuts : Marks := [([(1, .cols .cell (.cols .cell (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)))), (4, .cols .cell .cell), (5, .cols (.cols .cell .cell)
  .cell), (6, .cols (.cols .cell (.cols .cell .cell)) .cell), (7, .cols .cell .cell), (10, .cols (.cols .cell .cell) .cell)], [(3676801, 1116312213,
  9), (3863490, 1126419056, 4), (3924989, 1131778955, 0), (3925855, 1131881667, 0)]),
  ([(5, .cols (.cols .cell .cell) .cell), (10, .cols .cell .cell)], [(7985923, 1121925764, 6), (7986024, 1121932896, 6)])]

theorem lane1_9Sweep : slices ⟨90, 420, 331, 176, 11, 22, 550, byLoss 142⟩ (poles 90 11) (bulk 90 11 10) (slow 90 20 8) 6 15 11 6 32767 0 2 3670016 18
  3932160 [(0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (0, 15)] [(15, 6), (14, 4)] [] lane1_9Cuts 0 2 = true :=
  by decide +kernel

theorem lane1_9Table : hardAll true 65 (0) [] = true :=
  by decide +kernel

theorem lane1_9Codes0 : codesOn true 65 (0) 0 6 lane1_9Cuts = true :=
  by decide +kernel

theorem lane1_9Codes : codes true 65 (0) lane1_9Cuts = true :=
  codes_all (n := 6) lane1_9Codes0 (by decide +kernel)

def lane1_10Cuts : Marks := [([(43, .cols .cell .cell), (45, .cols (.cols .cell .cell) .cell), (53, .cols (.cols .cell .cell) .cell), (54, .cols (.cols .cell (.cols (.cols .cell
  .cell) .cell)) .cell), (56, .cols .cell (.cols .cell .cell)), (57, .cols .cell .cell), (58, .cols .cell (.cols .cell .cell)), (59, .cols .cell
  .cell), (60, .cols .cell (.cols .cell .cell)), (61, .cols (.cols .cell .cell) (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell
  (.cols .cell (.cols .cell (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)))))))))), (62, .cols .cell (.cols (.cols .cell .cell)
  .cell)), (63, .cols .cell .cell), (64, .cols .cell (.cols .cell .cell)), (65, .cols .cell .cell), (67, .cols .cell .cell), (68, .cols (.cols .cell
  .cell) .cell)], [(3998118, 1139149624, 65), (4052616, 1146868735, 64), (4121272, 1162761549, 60), (4145248, 1172605567, 57)])]

theorem lane1_10Sweep : slices ⟨90, 420, 481, 251, 16, 22, 550, byLoss 142⟩ (poles 90 16) (bulk 90 11 10) (slow 90 20 8) 6 15 16 6 32767 0 2 3932160
  18 4194304 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (0, 15)]
  [(15, 4), (14, 4), (13, 4), (12, 4), (11, 4), (10, 4), (9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] []
  lane1_10Cuts 0 1 = true :=
  by decide +kernel

theorem lane1_10Table : hardAll true 65 (0) [] = true :=
  by decide +kernel

theorem lane1_10Codes0 : codesOn true 65 (0) 0 4 lane1_10Cuts = true :=
  by decide +kernel

theorem lane1_10Codes : codes true 65 (0) lane1_10Cuts = true :=
  codes_all (n := 4) lane1_10Codes0 (by decide +kernel)

def lane1_11Cuts : Marks := [([(33, .cols .cell .cell), (45, .cols .cell .cell), (49, .cols .cell .cell), (50, .cols .cell .cell), (53, .cols .cell .cell), (54, .cols .cell
  (.cols .cell .cell)), (56, .cols (.cols .cell (.cols .cell .cell)) .cell), (57, .cols (.cols .cell .cell) .cell), (58, .cols (.cols .cell .cell)
  (.cols .cell .cell)), (59, .cols .cell .cell), (60, .cols .cell (.cols .cell .cell)), (61, .cols (.cols .cell .cell) .cell), (62, .cols .cell
  .cell), (64, .cols (.cols (.cols .cell .cell) .cell) .cell), (65, .cols (.cols .cell .cell) (.cols .cell (.cols .cell (.cols .cell (.cols .cell
  .cell))))), (66, .cols .cell (.cols .cell .cell)), (67, .cols .cell .cell), (68, .cols (.cols .cell .cell) (.cols .cell .cell))], [(8210788,
  1141627972, 65), (8294795, 1157250933, 61), (8299190, 1158264053, 61), (8360679, 1185953952, 54), (8370134, 1195990380, 52)])]

theorem lane1_11Sweep : slices ⟨90, 420, 481, 251, 16, 22, 550, byLoss 142⟩ (poles 90 16) (bulk 90 11 10) (slow 90 20 8) 6 14 16 6 32767 0 2 3932160
  18 4194304 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(15, 4),
  (14, 4), (13, 4), (12, 4), (11, 4), (10, 4), (9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane1_11Cuts 1 2 =
  true :=
  by decide +kernel

theorem lane1_11Table : hardAll true 65 (0) [] = true :=
  by decide +kernel

theorem lane1_11Codes0 : codesOn true 65 (0) 0 5 lane1_11Cuts = true :=
  by decide +kernel

theorem lane1_11Codes : codes true 65 (0) lane1_11Cuts = true :=
  codes_all (n := 5) lane1_11Codes0 (by decide +kernel)

end AsIf.Trigamma
