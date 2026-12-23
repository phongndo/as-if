import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 32, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane5_8Cuts : Marks := [([(4, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell), (4, .cols .cell .cell)], [(313349, 1106107631, 2)]),
  ([(3, .cols .cell .cell), (4, .cols (.cols .cell .cell) .cell)], []),
  ([(4, .cols .cell .cell), (5, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(849488, 1101507034, 0)]),
  ([(4, .cols .cell .cell)], []),
  ([(4, .cols (.cols .cell .cell) .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([(3, .cols (.cols .cell .cell) (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) .cell)), (4, .cols .cell .cell)], [(2655992,
  1114883766, 4)]),
  ([(4, .cols .cell .cell)], [(2934396, 1106322331, 2)]),
  ([(2, .cols .cell .cell)], [(3202753, 1103485516, 1)]),
  ([(2, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell), (4, .cols .cell .cell), (5, .cols (.cols (.cols .cell .cell) .cell) .cell)], []),
  ([(4, .cols (.cols .cell .cell) .cell)], [])]

theorem lane5_8Sweep : slices ⟨90, 182, 369, 195, 14, 18, 312, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 5 13 14 5 8191 0 32 32768 15
  65536 [(0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13)] [(12, 1), (13, 3), (12, 1)] [2397538] lane5_8Cuts 0 16 = true :=
  by decide +kernel

theorem lane5_8Table : hardAll true 69 (0) [2397538] = true :=
  by decide +kernel

theorem lane5_8Codes0 : codesOn true 69 (0) 0 5 lane5_8Cuts = true :=
  by decide +kernel

theorem lane5_8Codes : codes true 69 (0) lane5_8Cuts = true :=
  codes_all (n := 5) lane5_8Codes0 (by decide +kernel)

def lane5_9Cuts : Marks := [([(4, .cols .cell .cell), (5, .cols .cell (.cols .cell .cell))], []),
  ([(3, .cols (.cols .cell .cell) .cell), (4, .cols .cell .cell)], []),
  ([(3, .cols .cell .cell)], []),
  ([], []),
  ([(3, .cols (.cols .cell .cell) .cell)], []),
  ([(4, .cols (.cols .cell .cell) .cell)], [(5540133, 1114411058, 4)]),
  ([], []),
  ([(3, .cols (.cols .cell .cell) .cell), (4, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell), (3, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([], []),
  ([(4, .cols .cell .cell)], []),
  ([(3, .cols .cell .cell)], [(7131698, 1104831569, 1)]),
  ([(4, .cols (.cols .cell .cell) .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([], []),
  ([(3, .cols (.cols .cell (.cols .cell .cell)) .cell), (4, .cols (.cols .cell .cell) .cell), (5, .cols .cell (.cols .cell .cell))], [])]

theorem lane5_9Sweep : slices ⟨90, 182, 369, 195, 14, 18, 312, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 5 13 14 5 8191 0 32 32768 15
  65536 [(0, 10), (0, 11), (0, 12), (0, 13)] [(12, 1), (13, 3), (12, 1)] [] lane5_9Cuts 16 32 = true :=
  by decide +kernel

theorem lane5_9Table : hardAll true 69 (0) [] = true :=
  by decide +kernel

theorem lane5_9Codes0 : codesOn true 69 (0) 0 2 lane5_9Cuts = true :=
  by decide +kernel

theorem lane5_9Codes : codes true 69 (0) lane5_9Cuts = true :=
  codes_all (n := 2) lane5_9Codes0 (by decide +kernel)

end AsIf.Trigamma
