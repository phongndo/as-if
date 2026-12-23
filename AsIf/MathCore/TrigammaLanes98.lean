import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 98, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane13_5Cuts : Marks := [([(4, .cols .cell .cell)], []),
  ([(3, .cols .cell (.cols .cell .cell)), (4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([(3, .cols .cell .cell), (4, .cols (.cols (.cols .cell .cell) .cell) .cell)], []),
  ([(1, .cols .cell .cell)], [(5284081, 1101915468, 0)]),
  ([(4, .cols .cell (.cols .cell .cell))], []),
  ([(4, .cols .cell .cell)], []),
  ([(3, .cols .cell .cell)], [(6108367, 1105222482, 1)]),
  ([(2, .cols .cell .cell)], []),
  ([(3, .cols .cell (.cols .cell .cell))], [(6779122, 1101839284, 0)]),
  ([(3, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([(3, .cols .cell (.cols .cell .cell)), (4, .cols .cell (.cols .cell .cell))], []),
  ([(3, .cols .cell .cell), (4, .cols .cell .cell)], [(7350404, 1115574913, 3)]),
  ([(1, .cols .cell (.cols .cell .cell)), (3, .cols .cell (.cols .cell .cell))], []),
  ([], [(8016098, 1103186738, 0)]),
  ([(4, .cols .cell (.cols .cell .cell))], [])]

theorem lane13_5Sweep : slices ⟨90, 153, 283, 152, 16, 10, 283, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 9 0) 8 5 16 8 261151 8 8192 128 7
  256 [(8, 2), (8, 3), (8, 4), (8, 5)] [(5, 4)] [] lane13_5Cuts 16 32 = true :=
  by decide +kernel

theorem lane13_5Table : hardAll true 77 (0) [] = true :=
  by decide +kernel

theorem lane13_5Codes0 : codesOn true 77 (0) 0 5 lane13_5Cuts = true :=
  by decide +kernel

theorem lane13_5Codes : codes true 77 (0) lane13_5Cuts = true :=
  codes_all (n := 5) lane13_5Codes0 (by decide +kernel)

def lane13_6Cuts : Marks := [([(4, .cols .cell .cell)], [(292138, 1098624553, 2)]),
  ([], []),
  ([(3, .cols .cell (.cols .cell .cell))], [(1545525, 1097816591, 2)]),
  ([(3, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell), (3, .cols .cell .cell)], []),
  ([(3, .cols (.cols .cell .cell) .cell), (4, .cols .cell .cell)], [(3363124, 1097886106, 2)]),
  ([(3, .cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell)), (4, .cols .cell .cell)], [])]

theorem lane13_6Sweep : slices ⟨90, 198, 373, 197, 13, 10, 328, byLoss 113⟩ (poles 90 13) (bulk 90 13 10) (slow 90 11 0) 10 5 13 10 523295 9 8192 256
  7 384 [(9, 1), (9, 2), (9, 3), (9, 4), (9, 5)] [(5, 4)] [] lane13_6Cuts 0 8 = true :=
  by decide +kernel

theorem lane13_6Table : hardAll true 77 (0) [] = true :=
  by decide +kernel

theorem lane13_6Codes0 : codesOn true 77 (0) 0 3 lane13_6Cuts = true :=
  by decide +kernel

theorem lane13_6Codes : codes true 77 (0) lane13_6Cuts = true :=
  codes_all (n := 3) lane13_6Codes0 (by decide +kernel)

end AsIf.Trigamma
