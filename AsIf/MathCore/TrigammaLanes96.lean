import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 96, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane13_0Cuts : Marks := [([(2, .cols .cell .cell), (3, .cols .cell .cell), (5, .cols (.cols (.cols .cell .cell) .cell) .cell), (6, .cols .cell .cell), (8, .cols .cell .cell),
  (9, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(329757, 1151091634, 9), (681023, 1132839108, 4)]),
  ([(2, .cols .cell .cell), (4, .cols .cell .cell), (6, .cols .cell .cell), (7, .cols (.cols .cell .cell) .cell), (8, .cols .cell .cell), (9, .cols
  .cell .cell), (12, .cols .cell .cell), (13, .cols .cell (.cols .cell .cell))], [(1163333, 1130336241, 4), (1585222, 1129926848, 4), (1849397,
  1136413862, 6)])]

theorem lane13_0Sweep : slices ⟨90, 266, 511, 266, 16, 10, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 13 4 16 13 1047567 10 8192 1
  7 128 [(10, 0), (10, 1), (10, 2), (10, 3), (10, 4)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (0, 1)] [] lane13_0Cuts 0 2 = true :=
  by decide +kernel

theorem lane13_0Table : hardAll true 77 (0) [] = true :=
  by decide +kernel

theorem lane13_0Codes0 : codesOn true 77 (0) 0 5 lane13_0Cuts = true :=
  by decide +kernel

theorem lane13_0Codes : codes true 77 (0) lane13_0Cuts = true :=
  codes_all (n := 5) lane13_0Codes0 (by decide +kernel)

def lane13_1Cuts : Marks := [([(3, .cols .cell .cell), (4, .cols .cell (.cols .cell .cell)), (5, .cols (.cols .cell (.cols .cell .cell)) .cell), (8, .cols .cell .cell), (9, .cols
  .cell .cell), (11, .cols (.cols .cell .cell) .cell)], [(2919457, 1148291911, 8), (3021924, 1121479589, 2)]),
  ([(2, .cols (.cols .cell .cell) .cell), (3, .cols .cell .cell), (4, .cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))), (5, .cols .cell
  .cell), (9, .cols .cell (.cols .cell .cell)), (11, .cols .cell .cell), (12, .cols .cell .cell), (17, .cols .cell .cell)], [(4057140, 1136888827,
  6)])]

theorem lane13_1Sweep : slices ⟨90, 266, 511, 266, 16, 10, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 13 4 16 13 1047567 10 8192 1
  7 128 [(10, 0), (10, 1), (10, 2), (10, 3), (10, 4)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (0, 1)] [] lane13_1Cuts 2 4 = true :=
  by decide +kernel

theorem lane13_1Table : hardAll true 77 (0) [] = true :=
  by decide +kernel

theorem lane13_1Codes0 : codesOn true 77 (0) 0 3 lane13_1Cuts = true :=
  by decide +kernel

theorem lane13_1Codes : codes true 77 (0) lane13_1Cuts = true :=
  codes_all (n := 3) lane13_1Codes0 (by decide +kernel)

end AsIf.Trigamma
