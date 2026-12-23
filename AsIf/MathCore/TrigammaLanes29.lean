import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 29, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane4_20Cuts : Marks := [([(53, .cols .cell .cell), (55, .cols .cell .cell), (57, .cols .cell .cell), (58, .cols .cell .cell), (59, .cols .cell .cell), (60, .cols .cell
  .cell)], [(511907, 1155567083, 50)])]

theorem lane4_20Sweep : slices ⟨90, 247, 511, 266, 16, 19, 377, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 13 0) 13 12 16 13 532479 1 16
  458752 16 524288 [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12)] [(13, 4), (12, 4), (11,
  4), (10, 4), (9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane4_20Cuts 0 1 = true :=
  by decide +kernel

theorem lane4_20Table : hardAll true 68 (0) [] = true :=
  by decide +kernel

theorem lane4_20Codes0 : codesOn true 68 (0) 0 1 lane4_20Cuts = true :=
  by decide +kernel

theorem lane4_20Codes : codes true 68 (0) lane4_20Cuts = true :=
  codes_all (n := 1) lane4_20Codes0 (by decide +kernel)

def lane4_21Cuts : Marks := [([(41, .cols (.cols .cell .cell) .cell), (42, .cols .cell (.cols .cell .cell)), (51, .cols .cell .cell), (52, .cols (.cols (.cols .cell .cell) (.cols
  .cell .cell)) .cell), (53, .cols (.cols .cell .cell) .cell), (59, .cols .cell .cell)], [(1560991, 1156851067, 49)])]

theorem lane4_21Sweep : slices ⟨90, 247, 511, 266, 16, 19, 377, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 13 0) 13 13 16 13 532479 1 16
  458752 16 524288 [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13)] [(13, 4), (12,
  4), (11, 4), (10, 4), (9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane4_21Cuts 1 2 = true :=
  by decide +kernel

theorem lane4_21Table : hardAll true 68 (0) [] = true :=
  by decide +kernel

theorem lane4_21Codes0 : codesOn true 68 (0) 0 1 lane4_21Cuts = true :=
  by decide +kernel

theorem lane4_21Codes : codes true 68 (0) lane4_21Cuts = true :=
  codes_all (n := 1) lane4_21Codes0 (by decide +kernel)

def lane4_22Cuts : Marks := [([(50, .cols .cell .cell), (51, .cols .cell .cell), (53, .cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))) .cell),
  (55, .cols .cell .cell), (57, .cols .cell .cell), (59, .cols .cell .cell), (60, .cols .cell .cell)], [(2587860, 1131874814, 56), (3110966,
  1130807119, 56), (3138188, 1167536649, 47)])]

theorem lane4_22Sweep : slices ⟨90, 247, 511, 266, 16, 19, 377, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 13 0) 13 13 16 13 532479 1 16
  458752 16 524288 [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13)] [(13, 4), (12,
  4), (11, 4), (10, 4), (9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane4_22Cuts 2 3 = true :=
  by decide +kernel

theorem lane4_22Table : hardAll true 68 (0) [] = true :=
  by decide +kernel

theorem lane4_22Codes0 : codesOn true 68 (0) 0 3 lane4_22Cuts = true :=
  by decide +kernel

theorem lane4_22Codes : codes true 68 (0) lane4_22Cuts = true :=
  codes_all (n := 3) lane4_22Codes0 (by decide +kernel)

def lane4_23Cuts : Marks := [([(44, .cols (.cols .cell (.cols .cell .cell)) .cell), (49, .cols .cell .cell), (50, .cols .cell .cell), (51, .cols .cell .cell), (53, .cols .cell
  .cell), (54, .cols .cell (.cols (.cols .cell .cell) .cell)), (57, .cols .cell .cell), (59, .cols .cell .cell), (60, .cols .cell .cell)], [(3626192,
  1125280523, 57), (4189075, 1176314275, 45)])]

theorem lane4_23Sweep : slices ⟨90, 247, 511, 266, 16, 19, 377, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 13 0) 13 13 16 13 532479 1 16
  458752 16 524288 [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13)] [(13, 4), (12,
  4), (11, 4), (10, 4), (9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane4_23Cuts 3 4 = true :=
  by decide +kernel

theorem lane4_23Table : hardAll true 68 (0) [] = true :=
  by decide +kernel

theorem lane4_23Codes0 : codesOn true 68 (0) 0 2 lane4_23Cuts = true :=
  by decide +kernel

theorem lane4_23Codes : codes true 68 (0) lane4_23Cuts = true :=
  codes_all (n := 2) lane4_23Codes0 (by decide +kernel)

def lane4_24Cuts : Marks := [([(49, .cols .cell .cell), (51, .cols .cell .cell), (53, .cols (.cols .cell .cell) .cell), (56, .cols .cell (.cols .cell .cell)), (57, .cols .cell
  (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))), (58, .cols .cell (.cols (.cols .cell .cell) .cell)), (59, .cols .cell .cell)],
  [(4705383, 1153783299, 50)])]

theorem lane4_24Sweep : slices ⟨90, 247, 511, 266, 16, 19, 377, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 13 0) 13 13 16 13 532479 1 16
  458752 16 524288 [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13)] [(13, 4), (12,
  4), (11, 4), (10, 4), (9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane4_24Cuts 4 5 = true :=
  by decide +kernel

theorem lane4_24Table : hardAll true 68 (0) [] = true :=
  by decide +kernel

theorem lane4_24Codes0 : codesOn true 68 (0) 0 1 lane4_24Cuts = true :=
  by decide +kernel

theorem lane4_24Codes : codes true 68 (0) lane4_24Cuts = true :=
  codes_all (n := 1) lane4_24Codes0 (by decide +kernel)

def lane4_25Cuts : Marks := [([(38, .cols .cell .cell), (42, .cols .cell (.cols (.cols .cell .cell) .cell)), (45, .cols .cell .cell), (50, .cols (.cols .cell (.cols (.cols .cell
  .cell) .cell)) .cell), (51, .cols .cell .cell), (53, .cols .cell .cell), (57, .cols .cell .cell), (58, .cols .cell (.cols (.cols .cell .cell)
  .cell)), (59, .cols .cell .cell)], [(5713756, 1120360752, 58), (5749273, 1146579104, 52), (5753064, 1152197346, 50)])]

theorem lane4_25Sweep : slices ⟨90, 247, 511, 266, 16, 19, 377, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 13 0) 13 13 16 13 532479 1 16
  458752 16 524288 [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13)] [(13, 4), (12,
  4), (11, 4), (10, 4), (9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane4_25Cuts 5 6 = true :=
  by decide +kernel

theorem lane4_25Table : hardAll true 68 (0) [] = true :=
  by decide +kernel

theorem lane4_25Codes0 : codesOn true 68 (0) 0 3 lane4_25Cuts = true :=
  by decide +kernel

theorem lane4_25Codes : codes true 68 (0) lane4_25Cuts = true :=
  codes_all (n := 3) lane4_25Codes0 (by decide +kernel)

end AsIf.Trigamma
