import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 79, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane11_0Cuts : Marks := [([(3, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols .cell (.cols .cell .cell)), (10, .cols .cell .cell), (17, .cols .cell .cell)], [(332163,
  1122417877, 2)]),
  ([(2, .cols .cell .cell), (3, .cols (.cols .cell (.cols .cell .cell)) .cell), (4, .cols .cell (.cols .cell (.cols .cell .cell))), (5, .cols .cell
  .cell), (8, .cols .cell (.cols (.cols .cell .cell) .cell)), (9, .cols .cell .cell), (16, .cols .cell .cell)], []),
  ([(9, .cols .cell .cell), (11, .cols .cell .cell)], []),
  ([(3, .cols (.cols .cell .cell) .cell), (4, .cols .cell .cell), (5, .cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell), (8, .cols .cell
  .cell), (9, .cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell), (10, .cols .cell .cell)], [(1593692, 1124982619, 3), (2060708, 1120202632,
  2)])]

theorem lane11_0Sweep : slices ⟨90, 198, 411, 216, 16, 12, 328, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 11 0) 11 6 16 11 520255 7 2048 1 9
  512 [(7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (0, 1)] [] lane11_0Cuts 0 4 =
  true :=
  by decide +kernel

theorem lane11_0Table : hardAll true 75 (0) [] = true :=
  by decide +kernel

theorem lane11_0Codes0 : codesOn true 75 (0) 0 3 lane11_0Cuts = true :=
  by decide +kernel

theorem lane11_0Codes : codes true 75 (0) lane11_0Cuts = true :=
  codes_all (n := 3) lane11_0Codes0 (by decide +kernel)

def lane11_1Cuts : Marks := [([(3, .cols .cell .cell), (5, .cols .cell .cell), (7, .cols .cell .cell), (8, .cols .cell .cell), (11, .cols .cell .cell), (14, .cols .cell (.cols
  (.cols .cell .cell) .cell)), (16, .cols .cell (.cols .cell (.cols .cell .cell)))], [(2326656, 1149266295, 8)]),
  ([(2, .cols .cell .cell), (9, .cols (.cols .cell (.cols .cell .cell)) .cell), (12, .cols .cell .cell), (17, .cols .cell (.cols .cell (.cols .cell
  .cell)))], []),
  ([(4, .cols .cell (.cols (.cols .cell .cell) .cell)), (6, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols .cell .cell), (11, .cols .cell .cell),
  (13, .cols .cell .cell), (17, .cols .cell .cell)], []),
  ([(5, .cols .cell (.cols .cell .cell)), (9, .cols (.cols .cell (.cols .cell .cell)) .cell)], [])]

theorem lane11_1Sweep : slices ⟨90, 198, 411, 216, 16, 12, 328, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 11 0) 11 6 16 11 520255 7 2048 1 9
  512 [(7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (0, 1)] [] lane11_1Cuts 4 8 =
  true :=
  by decide +kernel

theorem lane11_1Table : hardAll true 75 (0) [] = true :=
  by decide +kernel

theorem lane11_1Codes0 : codesOn true 75 (0) 0 1 lane11_1Cuts = true :=
  by decide +kernel

theorem lane11_1Codes : codes true 75 (0) lane11_1Cuts = true :=
  codes_all (n := 1) lane11_1Codes0 (by decide +kernel)

end AsIf.Trigamma
