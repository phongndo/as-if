import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 116, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane15_6Cuts : Marks := [([(3, .cols (.cols .cell (.cols .cell .cell)) .cell)], [(159311, 1097350737, 2)]),
  ([(3, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([(3, .cols (.cols .cell .cell) (.cols .cell .cell))], [(1322334, 1094512893, 0)]),
  ([(4, .cols .cell .cell)], [(1798995, 1096408758, 1)]),
  ([], [(2228825, 1095265293, 0)]),
  ([(4, .cols .cell .cell)], [(2965342, 1094512898, 0)]),
  ([(2, .cols .cell .cell), (3, .cols (.cols .cell (.cols .cell .cell)) .cell), (4, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell), (4, .cols .cell .cell)], [])]

theorem lane15_6Sweep : slices ⟨90, 198, 373, 197, 13, 8, 328, byLoss 113⟩ (poles 90 13) (bulk 90 13 10) (slow 90 11 0) 10 3 13 10 524039 11 32768 64
  5 96 [(11, 0), (11, 1), (11, 2), (11, 3)] [(3, 4)] [] lane15_6Cuts 0 8 = true :=
  by decide +kernel

theorem lane15_6Table : hardAll true 79 (0) [] = true :=
  by decide +kernel

theorem lane15_6Codes0 : codesOn true 79 (0) 0 5 lane15_6Cuts = true :=
  by decide +kernel

theorem lane15_6Codes : codes true 79 (0) lane15_6Cuts = true :=
  codes_all (n := 5) lane15_6Codes0 (by decide +kernel)

def lane15_7Cuts : Marks := [([], [(4477269, 1095994759, 1)]),
  ([(2, .cols .cell .cell), (3, .cols (.cols .cell .cell) .cell), (4, .cols .cell .cell)], [(5042258, 1096629370, 1)]),
  ([(2, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([], []),
  ([(4, .cols .cell .cell)], []),
  ([], []),
  ([], [(7414354, 1096629373, 1), (7471427, 1100158909, 3)]),
  ([(4, .cols .cell .cell)], [(7936337, 1096859601, 1)])]

theorem lane15_7Sweep : slices ⟨90, 198, 373, 197, 13, 8, 328, byLoss 113⟩ (poles 90 13) (bulk 90 13 10) (slow 90 11 0) 10 3 13 10 524039 11 32768 64
  5 96 [(11, 1), (11, 2), (11, 3)] [(3, 4)] [] lane15_7Cuts 8 16 = true :=
  by decide +kernel

theorem lane15_7Table : hardAll true 79 (0) [] = true :=
  by decide +kernel

theorem lane15_7Codes0 : codesOn true 79 (0) 0 5 lane15_7Cuts = true :=
  by decide +kernel

theorem lane15_7Codes : codes true 79 (0) lane15_7Cuts = true :=
  codes_all (n := 5) lane15_7Codes0 (by decide +kernel)

end AsIf.Trigamma
