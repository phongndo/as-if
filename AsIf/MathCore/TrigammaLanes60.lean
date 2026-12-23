import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 60, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane8_17Cuts : Marks := [([(1, .cols .cell .cell)], []),
  ([], []),
  ([], [(4806463, 1096738875, 2)]),
  ([(1, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols .cell (.cols .cell .cell))], []),
  ([(1, .cols (.cols .cell .cell) .cell)], [(6084573, 1097030812, 2)]),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([(2, .cols .cell (.cols .cell (.cols (.cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))) .cell) (.cols .cell .cell))))], []),
  ([(2, .cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))], []),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols .cell .cell)], []),
  ([], []),
  ([], [(7919651, 1097165336, 1)]),
  ([], [(8280780, 1098651923, 1)])]

theorem lane8_17Sweep : slices ⟨90, 153, 319, 170, 14, 15, 283, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 9 11 14 9 231423 3 256 20480
  12 24576 [(3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11)] [(11, 1), (10, 2)] [] lane8_17Cuts 16 32 = true :=
  by decide +kernel

theorem lane8_17Table : hardAll true 72 (0) [] = true :=
  by decide +kernel

theorem lane8_17Codes0 : codesOn true 72 (0) 0 4 lane8_17Cuts = true :=
  by decide +kernel

theorem lane8_17Codes : codes true 72 (0) lane8_17Cuts = true :=
  codes_all (n := 4) lane8_17Codes0 (by decide +kernel)

def lane8_18Cuts : Marks := [([], []),
  ([(5, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(5, .cols .cell .cell)], [(1633952, 1114028407, 0), (1698394, 1108984640, 2)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(3, .cols .cell (.cols .cell .cell))], []),
  ([(1, .cols .cell .cell), (5, .cols .cell .cell)], []),
  ([], []),
  ([(3, .cols .cell (.cols .cell .cell))], []),
  ([], [(3958205, 1104850836, 3)])]

theorem lane8_18Sweep : slices ⟨90, 153, 319, 170, 14, 15, 283, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 9 10 14 9 230399 3 256 24576
  12 28672 [(3, 8), (3, 9), (3, 10)] [(10, 3), (9, 2)] [] lane8_18Cuts 0 16 = true :=
  by decide +kernel

theorem lane8_18Table : hardAll true 72 (0) [] = true :=
  by decide +kernel

theorem lane8_18Codes0 : codesOn true 72 (0) 0 3 lane8_18Cuts = true :=
  by decide +kernel

theorem lane8_18Codes : codes true 72 (0) lane8_18Cuts = true :=
  codes_all (n := 3) lane8_18Codes0 (by decide +kernel)

end AsIf.Trigamma
