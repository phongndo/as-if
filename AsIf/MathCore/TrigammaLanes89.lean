import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 89, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane12_3Cuts : Marks := [([(2, .cols .cell .cell), (3, .cols (.cols .cell .cell) .cell), (4, .cols .cell (.cols .cell .cell)), (13, .cols .cell .cell), (16, .cols .cell
  .cell)], []),
  ([(5, .cols .cell .cell), (9, .cols (.cols .cell .cell) .cell), (12, .cols .cell (.cols .cell (.cols .cell .cell))), (13, .cols .cell .cell)],
  [(6822133, 1116898688, 1), (7258237, 1132978161, 5)]),
  ([(2, .cols .cell .cell), (3, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([(5, .cols .cell .cell), (6, .cols .cell .cell), (13, .cols .cell .cell)], [])]

theorem lane12_3Sweep : slices ⟨90, 198, 411, 216, 16, 11, 328, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 11 0) 11 5 16 11 522271 8 4096 1 8
  256 [(8, 0), (8, 1), (8, 2), (8, 3), (8, 4), (8, 5)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (0, 1)] [] lane12_3Cuts 12 16 = true :=
  by decide +kernel

theorem lane12_3Table : hardAll true 76 (0) [] = true :=
  by decide +kernel

theorem lane12_3Codes0 : codesOn true 76 (0) 0 2 lane12_3Cuts = true :=
  by decide +kernel

theorem lane12_3Codes : codes true 76 (0) lane12_3Cuts = true :=
  codes_all (n := 2) lane12_3Codes0 (by decide +kernel)

def lane12_4Cuts : Marks := [([(4, .cols .cell .cell)], []),
  ([], []),
  ([(4, .cols .cell .cell)], []),
  ([(5, .cols .cell (.cols .cell .cell))], [(950577, 1111628648, 3)]),
  ([(4, .cols .cell .cell)], [(1147360, 1101992571, 0)]),
  ([(4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], [(1749381, 1106906087, 2)]),
  ([], [(1952144, 1106125741, 2)]),
  ([], []),
  ([(4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([(3, .cols .cell .cell), (4, .cols .cell .cell), (5, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([(4, .cols (.cols .cell .cell) .cell), (5, .cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell)], []),
  ([(4, .cols (.cols .cell .cell) .cell)], [(4047229, 1107406724, 2)])]

theorem lane12_4Sweep : slices ⟨90, 153, 319, 170, 14, 11, 283, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 9 6 14 9 260159 7 4096 256 8
  512 [(7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6)] [(5, 1), (6, 3), (5, 1)] [1263953, 1737045] lane12_4Cuts 0 16 = true :=
  by decide +kernel

theorem lane12_4Table : hardAll true 76 (0) [1263953, 1737045] = true :=
  by decide +kernel

theorem lane12_4Codes0 : codesOn true 76 (0) 0 5 lane12_4Cuts = true :=
  by decide +kernel

theorem lane12_4Codes : codes true 76 (0) lane12_4Cuts = true :=
  codes_all (n := 5) lane12_4Codes0 (by decide +kernel)

end AsIf.Trigamma
