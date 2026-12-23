import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 56, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane8_6Cuts : Marks := [([(2, .cols .cell .cell), (4, .cols .cell (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell))), (5, .cols .cell .cell), (8, .cols .cell
  .cell), (9, .cols .cell .cell), (13, .cols .cell (.cols .cell .cell)), (14, .cols .cell (.cols .cell .cell)), (15, .cols .cell .cell), (17, .cols
  .cell .cell)], [(6851117, 1126272700, 3), (7048231, 1122276488, 2), (7176435, 1183716966, 17), (7307417, 1194536973, 20)])]

theorem lane8_6Sweep : slices ⟨90, 266, 551, 286, 16, 15, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 9 16 14 1016319 5 256 1 12
  4096 [(5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7,
  4), (8, 4), (9, 4), (0, 1)] [] lane8_6Cuts 6 7 = true :=
  by decide +kernel

theorem lane8_6Table : hardAll true 72 (0) [] = true :=
  by decide +kernel

theorem lane8_6Codes0 : codesOn true 72 (0) 0 4 lane8_6Cuts = true :=
  by decide +kernel

theorem lane8_6Codes : codes true 72 (0) lane8_6Cuts = true :=
  codes_all (n := 4) lane8_6Codes0 (by decide +kernel)

def lane8_7Cuts : Marks := [([(4, .cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)), (5, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols .cell .cell), (13,
  .cols .cell .cell), (14, .cols .cell (.cols .cell .cell)), (17, .cols .cell .cell)], [(8225386, 1160768274, 12)])]

theorem lane8_7Sweep : slices ⟨90, 266, 551, 286, 16, 15, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 9 16 14 1016319 5 256 1 12
  4096 [(5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7,
  4), (8, 4), (9, 4), (0, 1)] [] lane8_7Cuts 7 8 = true :=
  by decide +kernel

theorem lane8_7Table : hardAll true 72 (0) [] = true :=
  by decide +kernel

theorem lane8_7Codes0 : codesOn true 72 (0) 0 1 lane8_7Cuts = true :=
  by decide +kernel

theorem lane8_7Codes : codes true 72 (0) lane8_7Cuts = true :=
  codes_all (n := 1) lane8_7Codes0 (by decide +kernel)

def lane8_8Cuts : Marks := [([], [(72976, 1102602696, 1)]),
  ([(5, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(498170, 1105121708, 2)]),
  ([(3, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell)], []),
  ([(2, .cols .cell .cell), (5, .cols .cell (.cols .cell .cell))], [(892067, 1102901537, 1)]),
  ([(3, .cols (.cols .cell .cell) .cell), (4, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell), (3, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([(5, .cols .cell (.cols .cell .cell))], []),
  ([(4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell), (5, .cols (.cols .cell (.cols .cell .cell)) .cell)], [(2397637, 1108883623, 3)]),
  ([(3, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell), (5, .cols (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)) .cell)],
  []),
  ([], []),
  ([], []),
  ([(3, .cols .cell (.cols (.cols .cell .cell) .cell))], []),
  ([(2, .cols (.cols .cell .cell) .cell), (4, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell), (4, .cols .cell .cell)], [])]

theorem lane8_8Sweep : slices ⟨90, 153, 319, 170, 14, 15, 283, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 9 10 14 9 230399 3 256 4096 12
  8192 [(3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10)] [(9, 1), (10, 3), (9, 1)] [3281723] lane8_8Cuts 0 16 = true :=
  by decide +kernel

theorem lane8_8Table : hardAll true 72 (0) [3281723] = true :=
  by decide +kernel

theorem lane8_8Codes0 : codesOn true 72 (0) 0 4 lane8_8Cuts = true :=
  by decide +kernel

theorem lane8_8Codes : codes true 72 (0) lane8_8Cuts = true :=
  codes_all (n := 4) lane8_8Codes0 (by decide +kernel)

end AsIf.Trigamma
