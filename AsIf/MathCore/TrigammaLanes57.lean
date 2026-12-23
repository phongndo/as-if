import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 57, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane8_9Cuts : Marks := [([(3, .cols .cell .cell), (4, .cols (.cols .cell .cell) .cell)], [(4331829, 1105902101, 2)]),
  ([(4, .cols .cell .cell)], [(4528374, 1106167109, 2)]),
  ([(2, .cols .cell .cell), (3, .cols .cell .cell), (4, .cols (.cols .cell .cell) .cell), (5, .cols (.cols (.cols .cell (.cols .cell .cell)) .cell)
  .cell)], [(4756805, 1109312419, 3)]),
  ([], [(5149207, 1112929255, 3)]),
  ([(4, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([(5, .cols .cell (.cols .cell .cell))], []),
  ([(4, .cols (.cols .cell .cell) .cell)], [(6364817, 1101649616, 0)]),
  ([(3, .cols (.cols .cell .cell) .cell), (4, .cols .cell .cell)], [(6623959, 1111908220, 3)]),
  ([(3, .cols (.cols .cell (.cols .cell .cell)) .cell), (4, .cols (.cols .cell .cell) .cell), (5, .cols (.cols .cell (.cols (.cols (.cols (.cols .cell
  .cell) .cell) .cell) .cell)) .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([], []),
  ([(3, .cols .cell .cell), (4, .cols (.cols .cell .cell) .cell), (5, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(7904202, 1103539485, 1)]),
  ([], [(8166279, 1103748529, 1), (8296487, 1107096723, 2)])]

theorem lane8_9Sweep : slices ⟨90, 153, 319, 170, 14, 15, 283, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 9 10 14 9 230399 3 256 4096 12
  8192 [(3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10)] [(9, 1), (10, 3), (9, 1)] [] lane8_9Cuts 16 32 = true :=
  by decide +kernel

theorem lane8_9Table : hardAll true 72 (0) [] = true :=
  by decide +kernel

theorem lane8_9Codes0 : codesOn true 72 (0) 0 9 lane8_9Cuts = true :=
  by decide +kernel

theorem lane8_9Codes : codes true 72 (0) lane8_9Cuts = true :=
  codes_all (n := 9) lane8_9Codes0 (by decide +kernel)

def lane8_10Cuts : Marks := [([(2, .cols .cell .cell)], []),
  ([(2, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell)], []),
  ([(2, .cols .cell .cell)], []),
  ([], [(828548, 1099001038, 1)]),
  ([(2, .cols .cell (.cols .cell .cell))], [(1091571, 1097121288, 1)]),
  ([(3, .cols .cell .cell)], []),
  ([(3, .cols .cell .cell)], []),
  ([(2, .cols .cell (.cols .cell .cell)), (3, .cols .cell .cell)], []),
  ([(2, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([(3, .cols .cell .cell)], []),
  ([(3, .cols .cell .cell)], []),
  ([(2, .cols (.cols .cell .cell) .cell)], []),
  ([(2, .cols .cell .cell)], [(3482504, 1099344263, 2)]),
  ([(2, .cols .cell .cell)], []),
  ([], [])]

theorem lane8_10Sweep : slices ⟨90, 153, 319, 170, 14, 15, 283, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 9 11 14 9 231423 3 256 8192 12
  12288 [(3, 7), (3, 8), (3, 9), (3, 10), (3, 11)] [(10, 1), (11, 1), (10, 1)] [1091023, 3875950] lane8_10Cuts 0 16 = true :=
  by decide +kernel

theorem lane8_10Table : hardAll true 72 (0) [1091023, 3875950] = true :=
  by decide +kernel

theorem lane8_10Codes0 : codesOn true 72 (0) 0 3 lane8_10Cuts = true :=
  by decide +kernel

theorem lane8_10Codes : codes true 72 (0) lane8_10Cuts = true :=
  codes_all (n := 3) lane8_10Codes0 (by decide +kernel)

end AsIf.Trigamma
