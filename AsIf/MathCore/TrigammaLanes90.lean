import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 90, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane12_5Cuts : Marks := [([(3, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([(2, .cols .cell (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell) .cell)), (4, .cols (.cols .cell .cell) .cell)], [(4925883,
  1103620852, 1)]),
  ([(4, .cols .cell .cell)], [(5218584, 1113827188, 4)]),
  ([(4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], [(5736729, 1113727791, 4)]),
  ([(3, .cols (.cols .cell .cell) .cell)], []),
  ([(4, .cols (.cols .cell .cell) .cell)], []),
  ([], [(6437327, 1102690925, 1)]),
  ([(5, .cols .cell .cell)], []),
  ([(3, .cols (.cols .cell (.cols .cell .cell)) .cell), (4, .cols .cell .cell)], []),
  ([], [(7260469, 1111325715, 3)]),
  ([], []),
  ([], [(7831882, 1109912623, 3)]),
  ([(4, .cols .cell .cell)], []),
  ([(3, .cols (.cols .cell (.cols .cell .cell)) .cell), (4, .cols .cell .cell)], [])]

theorem lane12_5Sweep : slices ⟨90, 153, 319, 170, 14, 11, 283, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 9 6 14 9 260159 7 4096 256 8
  512 [(7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6)] [(5, 1), (6, 3), (5, 1)] [7555382] lane12_5Cuts 16 32 = true :=
  by decide +kernel

theorem lane12_5Table : hardAll true 76 (0) [7555382] = true :=
  by decide +kernel

theorem lane12_5Codes0 : codesOn true 76 (0) 0 6 lane12_5Cuts = true :=
  by decide +kernel

theorem lane12_5Codes : codes true 76 (0) lane12_5Cuts = true :=
  codes_all (n := 6) lane12_5Codes0 (by decide +kernel)

def lane12_6Cuts : Marks := [([(2, .cols .cell .cell)], [(170546, 1099496236, 1)]),
  ([(1, .cols .cell .cell), (2, .cols (.cols .cell .cell) .cell)], []),
  ([(2, .cols (.cols .cell .cell) .cell)], [(758286, 1100441878, 1)]),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell)], [(1325612, 1099640388, 1)]),
  ([(2, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell)], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell))), (2, .cols .cell .cell)], [(2290426, 1094348891, 0)]),
  ([(1, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell)], []),
  ([(2, .cols .cell (.cols .cell (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell) .cell)))], []),
  ([(2, .cols .cell .cell)], [(3369643, 1095920817, 0)]),
  ([(2, .cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell))], []),
  ([(1, .cols .cell .cell), (2, .cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell))], [(3877568, 1095436027, 0)]),
  ([(2, .cols .cell .cell)], [])]

theorem lane12_6Sweep : slices ⟨90, 153, 319, 170, 16, 11, 283, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 9 0) 9 7 16 9 260223 7 4096 512 8
  768 [(7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6), (7, 7)] [(7, 2)] [] lane12_6Cuts 0 16 = true :=
  by decide +kernel

theorem lane12_6Table : hardAll true 76 (0) [] = true :=
  by decide +kernel

theorem lane12_6Codes0 : codesOn true 76 (0) 0 6 lane12_6Cuts = true :=
  by decide +kernel

theorem lane12_6Codes : codes true 76 (0) lane12_6Cuts = true :=
  codes_all (n := 6) lane12_6Codes0 (by decide +kernel)

end AsIf.Trigamma
