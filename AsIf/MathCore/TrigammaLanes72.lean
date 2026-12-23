import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 72, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane10_6Cuts : Marks := [([(5, .cols (.cols .cell .cell) .cell), (7, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell), (8, .cols .cell (.cols .cell (.cols .cell
  .cell))), (9, .cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell), (21, .cols .cell .cell)], [(6431238, 1132292950, 4)])]

theorem lane10_6Sweep : slices ⟨90, 266, 551, 286, 16, 13, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 7 16 14 1040511 7 1024 1
  10 1024 [(7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6), (7, 7)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (0, 1)] []
  lane10_6Cuts 6 7 = true :=
  by decide +kernel

theorem lane10_6Table : hardAll true 74 (0) [] = true :=
  by decide +kernel

theorem lane10_6Codes0 : codesOn true 74 (0) 0 1 lane10_6Cuts = true :=
  by decide +kernel

theorem lane10_6Codes : codes true 74 (0) lane10_6Cuts = true :=
  codes_all (n := 1) lane10_6Codes0 (by decide +kernel)

def lane10_7Cuts : Marks := [([(2, .cols .cell .cell), (3, .cols .cell .cell), (4, .cols .cell .cell), (5, .cols .cell (.cols .cell .cell)), (8, .cols .cell .cell), (9, .cols
  .cell .cell), (10, .cols .cell .cell), (13, .cols .cell .cell), (15, .cols .cell .cell), (16, .cols .cell .cell)], [(7839799, 1185765396, 17)])]

theorem lane10_7Sweep : slices ⟨90, 266, 551, 286, 16, 13, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 6 16 14 1040511 7 1024 1
  10 1024 [(7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (0, 1)] []
  lane10_7Cuts 7 8 = true :=
  by decide +kernel

theorem lane10_7Table : hardAll true 74 (0) [] = true :=
  by decide +kernel

theorem lane10_7Codes0 : codesOn true 74 (0) 0 1 lane10_7Cuts = true :=
  by decide +kernel

theorem lane10_7Codes : codes true 74 (0) lane10_7Cuts = true :=
  codes_all (n := 1) lane10_7Codes0 (by decide +kernel)

def lane10_8Cuts : Marks := [([], [(10141, 1101717070, 0)]),
  ([(4, .cols .cell .cell)], []),
  ([(3, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([(3, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell), (3, .cols (.cols .cell .cell) .cell), (4, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell)], [(1344588, 1114340426, 4)]),
  ([], []),
  ([(4, .cols .cell .cell)], []),
  ([(3, .cols .cell .cell), (4, .cols .cell .cell), (5, .cols .cell (.cols .cell .cell))], []),
  ([], [(2491553, 1112334733, 3), (2574262, 1101490052, 0)]),
  ([(4, .cols .cell .cell), (5, .cols .cell (.cols .cell .cell))], [(2729185, 1111087970, 3), (2819106, 1115515264, 4)]),
  ([(3, .cols .cell .cell)], []),
  ([], [(3262463, 1100875646, 0)]),
  ([(3, .cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))) .cell), (4, .cols .cell .cell)], []),
  ([], [(3794700, 1103233345, 1), (3843963, 1102041078, 1)]),
  ([(3, .cols (.cols .cell .cell) .cell), (4, .cols (.cols .cell .cell) .cell)], [])]

theorem lane10_8Sweep : slices ⟨90, 153, 319, 170, 14, 13, 283, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 9 8 14 9 254207 5 1024 1024 10
  2048 [(5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8)] [(7, 1), (8, 3), (7, 1)] [533882] lane10_8Cuts 0 16 = true :=
  by decide +kernel

theorem lane10_8Table : hardAll true 74 (0) [533882] = true :=
  by decide +kernel

theorem lane10_8Codes0 : codesOn true 74 (0) 0 9 lane10_8Cuts = true :=
  by decide +kernel

theorem lane10_8Codes : codes true 74 (0) lane10_8Cuts = true :=
  codes_all (n := 9) lane10_8Codes0 (by decide +kernel)

end AsIf.Trigamma
