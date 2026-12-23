import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 53, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane7_19Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([(3, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([(3, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([(5, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([(5, .cols .cell .cell)], [(6541879, 1108021632, 2)]),
  ([(5, .cols .cell .cell)], []),
  ([(3, .cols .cell (.cols .cell .cell))], [(6865896, 1101961379, 4)]),
  ([(1, .cols .cell .cell)], []),
  ([], [(7390664, 1102570491, 4)]),
  ([(5, .cols .cell .cell)], [(7790276, 1115352571, 0)]),
  ([(3, .cols .cell .cell)], []),
  ([(2, .cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))))), (5, .cols .cell .cell)], [(8243938, 1104577007, 3)])]

theorem lane7_19Sweep : slices ⟨90, 156, 319, 170, 14, 16, 286, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 9 11 14 9 198655 2 128 49152
  13 57344 [(2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11)] [(11, 3), (10, 2)] [] lane7_19Cuts 16 32 = true :=
  by decide +kernel

theorem lane7_19Table : hardAll true 71 (0) [] = true :=
  by decide +kernel

theorem lane7_19Codes0 : codesOn true 71 (0) 0 5 lane7_19Cuts = true :=
  by decide +kernel

theorem lane7_19Codes : codes true 71 (0) lane7_19Cuts = true :=
  codes_all (n := 5) lane7_19Codes0 (by decide +kernel)

def lane7_20Cuts : Marks := [([(28, .cols .cell (.cols .cell .cell)), (35, .cols .cell .cell), (36, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell), (37, .cols .cell
  .cell), (38, .cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell), (44, .cols .cell (.cols .cell .cell)), (45, .cols .cell .cell), (46,
  .cols .cell (.cols .cell .cell))], [(391808, 1158126653, 37), (587904, 1150421997, 39), (786311, 1217346922, 23), (848416, 1135336524, 42)])]

theorem lane7_20Sweep : slices ⟨90, 266, 551, 286, 16, 16, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 10 16 14 984063 4 128
  57344 13 65536 [(4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10)] [(10, 4), (9, 4), (8, 4), (7, 4), (6, 4),
  (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane7_20Cuts 0 1 = true :=
  by decide +kernel

theorem lane7_20Table : hardAll true 71 (0) [] = true :=
  by decide +kernel

theorem lane7_20Codes0 : codesOn true 71 (0) 0 4 lane7_20Cuts = true :=
  by decide +kernel

theorem lane7_20Codes : codes true 71 (0) lane7_20Cuts = true :=
  codes_all (n := 4) lane7_20Codes0 (by decide +kernel)

def lane7_21Cuts : Marks := [([(38, .cols (.cols .cell .cell) .cell), (39, .cols .cell .cell), (41, .cols (.cols .cell .cell) .cell), (45, .cols .cell .cell), (48, .cols .cell
  (.cols .cell .cell))], [(1177691, 1150064512, 39), (1238234, 1119390995, 46), (1637877, 1182098778, 32)])]

theorem lane7_21Sweep : slices ⟨90, 266, 551, 286, 16, 16, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 10 16 14 984063 4 128
  57344 13 65536 [(4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10)] [(10, 4), (9, 4), (8, 4), (7, 4), (6, 4),
  (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane7_21Cuts 1 2 = true :=
  by decide +kernel

theorem lane7_21Table : hardAll true 71 (0) [] = true :=
  by decide +kernel

theorem lane7_21Codes0 : codesOn true 71 (0) 0 3 lane7_21Cuts = true :=
  by decide +kernel

theorem lane7_21Codes : codes true 71 (0) lane7_21Cuts = true :=
  codes_all (n := 3) lane7_21Codes0 (by decide +kernel)

end AsIf.Trigamma
