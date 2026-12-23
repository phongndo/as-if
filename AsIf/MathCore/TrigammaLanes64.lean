import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 64, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane9_6Cuts : Marks := [([(2, .cols .cell .cell), (4, .cols .cell .cell), (5, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols .cell (.cols .cell .cell)), (11, .cols
  .cell .cell), (12, .cols (.cols .cell .cell) .cell), (13, .cols .cell .cell), (17, .cols .cell .cell)], [(6586690, 1159857226, 11), (6751258,
  1131858788, 4), (7193588, 1132770783, 5)])]

theorem lane9_6Sweep : slices ⟨90, 266, 551, 286, 16, 14, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 8 16 14 1032447 6 512 1 11
  2048 [(6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7), (6, 8)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8,
  4), (0, 1)] [] lane9_6Cuts 6 7 = true :=
  by decide +kernel

theorem lane9_6Table : hardAll true 73 (0) [] = true :=
  by decide +kernel

theorem lane9_6Codes0 : codesOn true 73 (0) 0 3 lane9_6Cuts = true :=
  by decide +kernel

theorem lane9_6Codes : codes true 73 (0) lane9_6Cuts = true :=
  codes_all (n := 3) lane9_6Codes0 (by decide +kernel)

def lane9_7Cuts : Marks := [([(3, .cols (.cols .cell .cell) .cell), (5, .cols (.cols .cell (.cols .cell .cell)) .cell), (9, .cols (.cols .cell (.cols .cell .cell)) .cell), (10,
  .cols .cell (.cols .cell .cell)), (12, .cols (.cols .cell .cell) .cell), (13, .cols .cell .cell), (17, .cols .cell .cell), (20, .cols .cell .cell)],
  [(8372912, 1141807592, 7)])]

theorem lane9_7Sweep : slices ⟨90, 266, 551, 286, 16, 14, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 8 16 14 1032447 6 512 1 11
  2048 [(6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7), (6, 8)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8,
  4), (0, 1)] [] lane9_7Cuts 7 8 = true :=
  by decide +kernel

theorem lane9_7Table : hardAll true 73 (0) [] = true :=
  by decide +kernel

theorem lane9_7Codes0 : codesOn true 73 (0) 0 1 lane9_7Cuts = true :=
  by decide +kernel

theorem lane9_7Codes : codes true 73 (0) lane9_7Cuts = true :=
  codes_all (n := 1) lane9_7Codes0 (by decide +kernel)

def lane9_8Cuts : Marks := [([(4, .cols (.cols .cell .cell) .cell)], []),
  ([(4, .cols .cell .cell)], [(412379, 1108932624, 3)]),
  ([(3, .cols (.cols .cell .cell) .cell)], []),
  ([], [(839051, 1104115325, 1)]),
  ([], []),
  ([(4, .cols (.cols .cell (.cols .cell .cell)) .cell)], [(1379686, 1104365612, 1)]),
  ([(4, .cols .cell .cell)], []),
  ([], []),
  ([(4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([(3, .cols (.cols .cell .cell) .cell), (4, .cols .cell .cell), (5, .cols .cell (.cols .cell .cell))], [(3262694, 1113364028, 4)]),
  ([(4, .cols .cell .cell)], []),
  ([], []),
  ([(2, .cols .cell .cell), (4, .cols .cell .cell)], [])]

theorem lane9_8Sweep : slices ⟨90, 153, 319, 170, 14, 14, 283, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 9 9 14 9 246271 4 512 2048 11
  4096 [(4, 6), (4, 7), (4, 8), (4, 9)] [(8, 1), (9, 3), (8, 1)] [1674249] lane9_8Cuts 0 16 = true :=
  by decide +kernel

theorem lane9_8Table : hardAll true 73 (0) [1674249] = true :=
  by decide +kernel

theorem lane9_8Codes0 : codesOn true 73 (0) 0 4 lane9_8Cuts = true :=
  by decide +kernel

theorem lane9_8Codes : codes true 73 (0) lane9_8Cuts = true :=
  codes_all (n := 4) lane9_8Codes0 (by decide +kernel)

end AsIf.Trigamma
