import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 111, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane14_13Cuts : Marks := [([], []),
  ([(1, .cols .cell .cell)], [(5039442, 1095614492, 2)]),
  ([(2, .cols (.cols .cell .cell) (.cols .cell .cell))], []),
  ([(1, .cols (.cols .cell .cell) .cell)], [(6104437, 1099640479, 0)]),
  ([(2, .cols .cell (.cols .cell (.cols .cell .cell)))], []),
  ([], [(7087424, 1094255041, 3)]),
  ([(2, .cols .cell .cell)], [(7621450, 1094944698, 3)]),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols .cell .cell)], [(8036715, 1098624643, 1)])]

theorem lane14_13Sweep : slices ⟨90, 198, 373, 197, 13, 9, 328, byLoss 113⟩ (poles 90 13) (bulk 90 13 10) (slow 90 11 0) 10 4 13 10 523791 10 16384
  320 6 384 [(10, 1), (10, 2), (10, 3), (10, 4)] [(4, 4)] [] lane14_13Cuts 8 16 = true :=
  by decide +kernel

theorem lane14_13Table : hardAll true 78 (0) [] = true :=
  by decide +kernel

theorem lane14_13Codes0 : codesOn true 78 (0) 0 5 lane14_13Cuts = true :=
  by decide +kernel

theorem lane14_13Codes : codes true 78 (0) lane14_13Cuts = true :=
  codes_all (n := 5) lane14_13Codes0 (by decide +kernel)

def lane14_14Cuts : Marks := [([], []),
  ([], []),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([(1, .cols .cell .cell), (2, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell), (4, .cols .cell .cell)], []),
  ([(2, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([(2, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([(1, .cols .cell .cell), (2, .cols .cell .cell)], []),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) .cell), (3, .cols .cell .cell)], []),
  ([(1, .cols .cell .cell)], []),
  ([(1, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([(1, .cols .cell .cell)], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], []),
  ([(1, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([], [])]

theorem lane14_14Sweep : slices ⟨90, 153, 283, 152, 16, 9, 283, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 9 0) 8 4 16 8 261647 9 16384 384 6
  448 [(9, 0), (9, 1), (9, 2), (9, 3), (9, 4)] [(4, 4)] [] lane14_14Cuts 0 16 = true :=
  by decide +kernel

theorem lane14_14Table : hardAll true 78 (0) [] = true :=
  by decide +kernel

theorem lane14_14Codes0 : codesOn true 78 (0) 0 0 lane14_14Cuts = true :=
  by decide +kernel

theorem lane14_14Codes : codes true 78 (0) lane14_14Cuts = true :=
  codes_all (n := 0) lane14_14Codes0 (by decide +kernel)

end AsIf.Trigamma
