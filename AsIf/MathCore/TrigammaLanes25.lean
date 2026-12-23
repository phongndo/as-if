import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 25, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane4_8Cuts : Marks := [([(3, .cols (.cols .cell .cell) .cell), (4, .cols (.cols .cell .cell) .cell)], [(128488, 1101167437, 0)]),
  ([(2, .cols .cell .cell), (3, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell), (4, .cols .cell .cell), (5, .cols (.cols .cell (.cols
  .cell .cell)) .cell)], []),
  ([(1, .cols .cell .cell), (4, .cols .cell .cell), (5, .cols .cell (.cols .cell .cell))], [(1116373, 1115462078, 4), (1116478, 1115413725, 4),
  (1168195, 1102480541, 1)]),
  ([(3, .cols .cell (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) .cell)), (4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], [(2187819, 1108576379, 2), (2204949, 1104774746, 1)]),
  ([(4, .cols (.cols .cell .cell) .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([], [(3785271, 1103248669, 1)])]

theorem lane4_8Sweep : slices ⟨90, 198, 395, 208, 14, 19, 328, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 11 0) 5 14 14 5 16383 0 16 65536 16
  131072 [(0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(13, 1), (14, 3), (13, 1)] [82784, 83261] lane4_8Cuts 0 8 = true :=
  by decide +kernel

theorem lane4_8Table : hardAll true 68 (0) [82784, 83261] = true :=
  by decide +kernel

theorem lane4_8Codes0 : codesOn true 68 (0) 0 7 lane4_8Cuts = true :=
  by decide +kernel

theorem lane4_8Codes : codes true 68 (0) lane4_8Cuts = true :=
  codes_all (n := 7) lane4_8Codes0 (by decide +kernel)

def lane4_9Cuts : Marks := [([(4, .cols .cell .cell)], [(4261045, 1115824727, 4), (4312251, 1102769103, 1)]),
  ([(4, .cols .cell .cell), (5, .cols .cell .cell)], [(4797721, 1111308281, 3), (4848477, 1100997048, 0)]),
  ([], []),
  ([(4, .cols (.cols .cell .cell) .cell), (5, .cols .cell .cell)], [(5856692, 1108803442, 3)]),
  ([(3, .cols (.cols .cell .cell) .cell), (4, .cols .cell .cell), (5, .cols .cell (.cols .cell .cell))], []),
  ([(2, .cols .cell .cell), (4, .cols (.cols .cell .cell) .cell)], [(6914842, 1107030082, 2)]),
  ([(4, .cols (.cols .cell .cell) .cell)], []),
  ([(4, .cols .cell .cell)], [(7963993, 1106863956, 2), (7977434, 1103661770, 1), (7989411, 1101649885, 0)])]

theorem lane4_9Sweep : slices ⟨90, 198, 395, 208, 14, 19, 328, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 11 0) 5 14 14 5 16383 0 16 65536 16
  131072 [(0, 11), (0, 12), (0, 13), (0, 14)] [(13, 1), (14, 3), (13, 1)] [4808511] lane4_9Cuts 8 16 = true :=
  by decide +kernel

theorem lane4_9Table : hardAll true 68 (0) [4808511] = true :=
  by decide +kernel

theorem lane4_9Codes0 : codesOn true 68 (0) 0 9 lane4_9Cuts = true :=
  by decide +kernel

theorem lane4_9Codes : codes true 68 (0) lane4_9Cuts = true :=
  codes_all (n := 9) lane4_9Codes0 (by decide +kernel)

def lane4_10Cuts : Marks := [([(2, .cols .cell .cell), (4, .cols .cell .cell)], [(172736, 1096064475, 1)]),
  ([(2, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([(3, .cols (.cols .cell (.cols .cell .cell)) .cell)], [(1196380, 1099121228, 2)]),
  ([], [(1740819, 1096574406, 1)]),
  ([(4, .cols .cell .cell)], [(2237061, 1099853451, 3), (2257378, 1097499626, 2), (2260149, 1097151491, 2), (2281460, 1095052247, 0)]),
  ([(2, .cols .cell .cell)], [(2753550, 1100716819, 3)]),
  ([(3, .cols (.cols (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))) .cell) .cell), (4, .cols .cell .cell)], [(3334126, 1094749925, 0),
  (3334533, 1094720825, 0)]),
  ([], [(3808947, 1099956403, 3)])]

theorem lane4_10Sweep : slices ⟨90, 198, 367, 194, 13, 19, 328, byLoss 113⟩ (poles 90 13) (bulk 90 13 10) (slow 90 11 0) 5 14 13 5 16383 0 16 131072
  16 196608 [(0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(14, 4)] [] lane4_10Cuts 0 8 = true :=
  by decide +kernel

theorem lane4_10Table : hardAll true 68 (0) [] = true :=
  by decide +kernel

theorem lane4_10Codes0 : codesOn true 68 (0) 0 11 lane4_10Cuts = true :=
  by decide +kernel

theorem lane4_10Codes : codes true 68 (0) lane4_10Cuts = true :=
  codes_all (n := 11) lane4_10Codes0 (by decide +kernel)

end AsIf.Trigamma
