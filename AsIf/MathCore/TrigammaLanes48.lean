import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 48, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane7_8Cuts : Marks := [([], [(14514, 1103110009, 1)]),
  ([(4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], [(600556, 1109591293, 3)]),
  ([(4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], [(1716324, 1107042590, 2)]),
  ([(4, .cols .cell .cell)], [(1974810, 1114572572, 4)]),
  ([(5, .cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell)], []),
  ([], []),
  ([(4, .cols .cell .cell), (5, .cols .cell (.cols .cell .cell))], [(2634414, 1105760581, 2)]),
  ([], []),
  ([(3, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell), (4, .cols (.cols .cell .cell) .cell)], [(3352669, 1110357643, 3)]),
  ([(5, .cols .cell (.cols .cell .cell))], [(3616843, 1107101978, 2)]),
  ([(2, .cols .cell .cell), (3, .cols (.cols .cell (.cols .cell .cell)) .cell), (4, .cols .cell .cell)], []),
  ([(5, .cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell)], [])]

theorem lane7_8Sweep : slices ⟨90, 156, 319, 170, 14, 16, 286, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 9 11 14 9 198655 2 128 8192 13
  16384 [(2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11)] [(10, 1), (11, 3), (10, 1)] [] lane7_8Cuts 0 16 = true :=
  by decide +kernel

theorem lane7_8Table : hardAll true 71 (0) [] = true :=
  by decide +kernel

theorem lane7_8Codes0 : codesOn true 71 (0) 0 7 lane7_8Cuts = true :=
  by decide +kernel

theorem lane7_8Codes : codes true 71 (0) lane7_8Cuts = true :=
  codes_all (n := 7) lane7_8Codes0 (by decide +kernel)

def lane7_9Cuts : Marks := [([(4, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell)], []),
  ([(3, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([(4, .cols (.cols .cell .cell) .cell)], [(5449365, 1111350081, 3)]),
  ([(4, .cols .cell .cell), (5, .cols (.cols .cell .cell) .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell), (5, .cols .cell (.cols .cell .cell))], []),
  ([(4, .cols .cell .cell)], []),
  ([], []),
  ([(1, .cols .cell (.cols (.cols .cell .cell) .cell))], []),
  ([(3, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([(3, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([(2, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell), (5, .cols .cell .cell)], [])]

theorem lane7_9Sweep : slices ⟨90, 156, 319, 170, 14, 16, 286, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 9 11 14 9 198655 2 128 8192 13
  16384 [(2, 7), (2, 8), (2, 9), (2, 10), (2, 11)] [(10, 1), (11, 3), (10, 1)] [7285038] lane7_9Cuts 16 32 = true :=
  by decide +kernel

theorem lane7_9Table : hardAll true 71 (0) [7285038] = true :=
  by decide +kernel

theorem lane7_9Codes0 : codesOn true 71 (0) 0 1 lane7_9Cuts = true :=
  by decide +kernel

theorem lane7_9Codes : codes true 71 (0) lane7_9Cuts = true :=
  codes_all (n := 1) lane7_9Codes0 (by decide +kernel)

end AsIf.Trigamma
