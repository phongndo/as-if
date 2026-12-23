import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 81, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane11_4Cuts : Marks := [([(4, .cols .cell .cell)], [(37730, 1104135984, 1)]),
  ([(4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell), (3, .cols .cell (.cols .cell .cell)), (4, .cols .cell .cell)], []),
  ([], []),
  ([(4, .cols .cell .cell)], [(1536769, 1107244955, 2)]),
  ([], []),
  ([(4, .cols (.cols .cell .cell) .cell), (5, .cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell), (5, .cols .cell (.cols .cell .cell))], []),
  ([(2, .cols .cell .cell)], [(2781772, 1112526748, 3), (2867876, 1109442636, 3)]),
  ([], []),
  ([(2, .cols .cell .cell), (3, .cols (.cols .cell .cell) .cell), (4, .cols .cell .cell)], [(3334730, 1112613475, 3)]),
  ([], []),
  ([(3, .cols (.cols .cell .cell) .cell)], []),
  ([(2, .cols .cell .cell), (3, .cols .cell .cell), (4, .cols .cell .cell)], [])]

theorem lane11_4Sweep : slices ⟨90, 153, 319, 170, 14, 12, 283, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 9 7 14 9 258175 6 2048 512 9
  1024 [(6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7)] [(6, 1), (7, 3), (6, 1)] [848568, 1495681, 2380728, 3236483] lane11_4Cuts 0 16 = true :=
  by decide +kernel

theorem lane11_4Table : hardAll true 75 (0) [848568, 1495681, 2380728, 3236483] = true :=
  by decide +kernel

theorem lane11_4Codes0 : codesOn true 75 (0) 0 5 lane11_4Cuts = true :=
  by decide +kernel

theorem lane11_4Codes : codes true 75 (0) lane11_4Cuts = true :=
  codes_all (n := 5) lane11_4Codes0 (by decide +kernel)

def lane11_5Cuts : Marks := [([(4, .cols .cell .cell)], [(4379546, 1102778263, 1)]),
  ([(2, .cols .cell .cell), (5, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell)], []),
  ([], []),
  ([(4, .cols .cell .cell)], []),
  ([(2, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell), (4, .cols .cell .cell)], [(5628506, 1111943802, 3), (5698428, 1103473063, 1)]),
  ([(2, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([(3, .cols (.cols .cell .cell) (.cols .cell .cell))], []),
  ([(2, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([], [(6709836, 1112526772, 3)]),
  ([(3, .cols (.cols .cell .cell) .cell), (4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], [(7225981, 1110651579, 3)]),
  ([(4, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell), (4, .cols .cell .cell), (5, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell)], [])]

theorem lane11_5Sweep : slices ⟨90, 153, 319, 170, 14, 12, 283, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 9 7 14 9 258175 6 2048 512 9
  1024 [(6, 3), (6, 4), (6, 5), (6, 6), (6, 7)] [(6, 1), (7, 3), (6, 1)] [] lane11_5Cuts 16 32 = true :=
  by decide +kernel

theorem lane11_5Table : hardAll true 75 (0) [] = true :=
  by decide +kernel

theorem lane11_5Codes0 : codesOn true 75 (0) 0 5 lane11_5Cuts = true :=
  by decide +kernel

theorem lane11_5Codes : codes true 75 (0) lane11_5Cuts = true :=
  codes_all (n := 5) lane11_5Codes0 (by decide +kernel)

end AsIf.Trigamma
