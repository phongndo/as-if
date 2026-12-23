import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 37, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane5_19Cuts : Marks := [([(3, .cols .cell (.cols .cell .cell)), (5, .cols .cell .cell)], []),
  ([], []),
  ([], [(4937927, 1109642240, 2), (4946559, 1115217087, 0)]),
  ([], []),
  ([(3, .cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell) .cell)], [(5471993, 1115994423, 0)]),
  ([(3, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([(3, .cols .cell .cell)], []),
  ([], []),
  ([(5, .cols .cell .cell)], []),
  ([(1, .cols .cell .cell), (3, .cols .cell (.cols .cell .cell))], []),
  ([(3, .cols .cell (.cols .cell .cell))], [(7275129, 1101018798, 4)]),
  ([], []),
  ([(5, .cols .cell .cell)], []),
  ([], []),
  ([], [])]

theorem lane5_19Sweep : slices ⟨90, 182, 369, 195, 14, 18, 312, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 5 13 14 5 8191 0 32 196608 15
  229376 [(0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13)] [(13, 3), (12, 2)] [] lane5_19Cuts 16 32 = true :=
  by decide +kernel

theorem lane5_19Table : hardAll true 69 (0) [] = true :=
  by decide +kernel

theorem lane5_19Codes0 : codesOn true 69 (0) 0 4 lane5_19Cuts = true :=
  by decide +kernel

theorem lane5_19Codes : codes true 69 (0) lane5_19Cuts = true :=
  codes_all (n := 4) lane5_19Codes0 (by decide +kernel)

def lane5_20Cuts : Marks := [([(21, .cols .cell .cell), (38, .cols .cell .cell), (45, .cols (.cols .cell .cell) .cell), (46, .cols .cell .cell), (47, .cols .cell .cell), (53,
  .cols .cell (.cols .cell .cell)), (54, .cols .cell (.cols .cell .cell)), (55, .cols .cell .cell)], [(782190, 1164894885, 44), (784237, 1180625162,
  40)])]

theorem lane5_20Sweep : slices ⟨90, 266, 551, 286, 16, 18, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 12 16 14 790527 2 32
  229376 15 262144 [(2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12)] [(12, 4), (11, 4), (10,
  4), (9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane5_20Cuts 0 1 = true :=
  by decide +kernel

theorem lane5_20Table : hardAll true 69 (0) [] = true :=
  by decide +kernel

theorem lane5_20Codes0 : codesOn true 69 (0) 0 2 lane5_20Cuts = true :=
  by decide +kernel

theorem lane5_20Codes : codes true 69 (0) lane5_20Cuts = true :=
  codes_all (n := 2) lane5_20Codes0 (by decide +kernel)

def lane5_21Cuts : Marks := [([(23, .cols .cell .cell), (33, .cols .cell .cell), (47, .cols .cell .cell), (48, .cols .cell (.cols .cell .cell)), (49, .cols .cell .cell), (51,
  .cols .cell .cell), (55, .cols .cell .cell), (56, .cols (.cols .cell .cell) .cell)], [(1560115, 1138035002, 50), (2088907, 1149077899, 48)])]

theorem lane5_21Sweep : slices ⟨90, 266, 551, 286, 16, 18, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 12 16 14 790527 2 32
  229376 15 262144 [(2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12)] [(12, 4), (11, 4), (10,
  4), (9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [1300830] lane5_21Cuts 1 2 = true :=
  by decide +kernel

theorem lane5_21Table : hardAll true 69 (0) [1300830] = true :=
  by decide +kernel

theorem lane5_21Codes0 : codesOn true 69 (0) 0 2 lane5_21Cuts = true :=
  by decide +kernel

theorem lane5_21Codes : codes true 69 (0) lane5_21Cuts = true :=
  codes_all (n := 2) lane5_21Codes0 (by decide +kernel)

end AsIf.Trigamma
