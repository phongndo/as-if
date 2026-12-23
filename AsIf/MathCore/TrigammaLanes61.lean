import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 61, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane8_19Cuts : Marks := [([(3, .cols (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell) .cell) (.cols .cell .cell))], []),
  ([(3, .cols (.cols .cell (.cols .cell .cell)) .cell)], [(4547480, 1103069512, 4)]),
  ([], []),
  ([], []),
  ([(1, .cols .cell (.cols (.cols .cell .cell) .cell))], []),
  ([], []),
  ([], [(6021668, 1102079518, 4)]),
  ([], []),
  ([(5, .cols .cell .cell)], []),
  ([(3, .cols .cell (.cols .cell .cell))], []),
  ([], [(7070318, 1102264636, 4)]),
  ([], []),
  ([], []),
  ([(3, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([(5, .cols .cell .cell)], []),
  ([], [])]

theorem lane8_19Sweep : slices ⟨90, 153, 319, 170, 14, 15, 283, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 9 10 14 9 230399 3 256 24576
  12 28672 [(3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10)] [(10, 3), (9, 2)] [4744276] lane8_19Cuts 16 32 = true :=
  by decide +kernel

theorem lane8_19Table : hardAll true 72 (0) [4744276] = true :=
  by decide +kernel

theorem lane8_19Codes0 : codesOn true 72 (0) 0 3 lane8_19Cuts = true :=
  by decide +kernel

theorem lane8_19Codes : codes true 72 (0) lane8_19Cuts = true :=
  codes_all (n := 3) lane8_19Codes0 (by decide +kernel)

def lane8_20Cuts : Marks := [([(33, .cols (.cols .cell .cell) .cell), (35, .cols .cell .cell), (37, .cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))), (42, .cols .cell
  (.cols .cell .cell))], [(161445, 1128170369, 40), (259463, 1125693179, 41), (521949, 1128764736, 40), (1014451, 1142069555, 37), (1044779,
  1117500456, 43)])]

theorem lane8_20Sweep : slices ⟨90, 266, 551, 286, 16, 15, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 9 16 14 1016319 5 256
  28672 12 32768 [(5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9)] [(9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3,
  4), (2, 4), (1, 4), (0, 8)] [] lane8_20Cuts 0 1 = true :=
  by decide +kernel

theorem lane8_20Table : hardAll true 72 (0) [] = true :=
  by decide +kernel

theorem lane8_20Codes0 : codesOn true 72 (0) 0 5 lane8_20Cuts = true :=
  by decide +kernel

theorem lane8_20Codes : codes true 72 (0) lane8_20Cuts = true :=
  codes_all (n := 5) lane8_20Codes0 (by decide +kernel)

def lane8_21Cuts : Marks := [([(21, .cols .cell .cell), (30, .cols (.cols .cell .cell) .cell), (31, .cols .cell .cell), (33, .cols .cell .cell), (37, .cols .cell .cell), (39,
  .cols .cell .cell), (41, .cols .cell (.cols .cell .cell)), (42, .cols .cell (.cols (.cols .cell .cell) .cell))], [(1342682, 1154417677, 34)])]

theorem lane8_21Sweep : slices ⟨90, 266, 551, 286, 16, 15, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 9 16 14 1016319 5 256
  28672 12 32768 [(5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9)] [(9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3,
  4), (2, 4), (1, 4), (0, 8)] [] lane8_21Cuts 1 2 = true :=
  by decide +kernel

theorem lane8_21Table : hardAll true 72 (0) [] = true :=
  by decide +kernel

theorem lane8_21Codes0 : codesOn true 72 (0) 0 1 lane8_21Cuts = true :=
  by decide +kernel

theorem lane8_21Codes : codes true 72 (0) lane8_21Cuts = true :=
  codes_all (n := 1) lane8_21Codes0 (by decide +kernel)

end AsIf.Trigamma
