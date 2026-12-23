import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 82, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane11_6Cuts : Marks := [([(2, .cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell))], []),
  ([(2, .cols .cell .cell)], []),
  ([(2, .cols .cell (.cols (.cols .cell .cell) .cell))], []),
  ([(2, .cols .cell .cell)], []),
  ([], [(1074385, 1097868297, 1)]),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols (.cols .cell .cell) .cell)], [(1434900, 1096800698, 0)]),
  ([(2, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell)], [(2053585, 1094641439, 0)]),
  ([], []),
  ([(2, .cols .cell .cell)], [(2377031, 1096107283, 0)]),
  ([], [(2733274, 1097713473, 1), (2856086, 1098945903, 1)]),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols (.cols .cell .cell) (.cols (.cols (.cols .cell .cell) .cell) .cell))], [(2909684, 1094348711, 0)]),
  ([(2, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols .cell .cell), (2, .cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell)))], []),
  ([(2, .cols .cell .cell)], []),
  ([(1, .cols .cell .cell), (2, .cols .cell .cell)], [(4150729, 1094712463, 0)])]

theorem lane11_6Sweep : slices ⟨90, 153, 319, 170, 16, 12, 283, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 9 0) 9 8 16 9 258303 6 2048 1024 9
  1536 [(6, 4), (6, 5), (6, 6), (6, 7), (6, 8)] [(8, 2)] [] lane11_6Cuts 0 16 = true :=
  by decide +kernel

theorem lane11_6Table : hardAll true 75 (0) [] = true :=
  by decide +kernel

theorem lane11_6Codes0 : codesOn true 75 (0) 0 8 lane11_6Cuts = true :=
  by decide +kernel

theorem lane11_6Codes : codes true 75 (0) lane11_6Cuts = true :=
  codes_all (n := 8) lane11_6Codes0 (by decide +kernel)

def lane11_7Cuts : Marks := [([(2, .cols (.cols .cell .cell) .cell)], [(4384240, 1094380799, 0)]),
  ([(2, .cols .cell .cell)], []),
  ([], [(4953241, 1098915316, 1)]),
  ([(2, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell)], [(5629129, 1098009350, 1)]),
  ([(1, .cols .cell .cell), (2, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell)], []),
  ([(2, .cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell)))], [(6558964, 1097286752, 1), (6620381, 1097662778, 1)]),
  ([(2, .cols .cell .cell)], []),
  ([(2, .cols .cell (.cols .cell (.cols .cell .cell)))], []),
  ([(2, .cols (.cols .cell .cell) .cell)], [(7394796, 1094413266, 0)]),
  ([(1, .cols (.cols .cell .cell) .cell)], [(7783780, 1095753083, 0)]),
  ([(2, .cols .cell .cell)], [(7976200, 1096978217, 0)]),
  ([], [])]

theorem lane11_7Sweep : slices ⟨90, 153, 319, 170, 16, 12, 283, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 9 0) 9 8 16 9 258303 6 2048 1024 9
  1536 [(6, 5), (6, 6), (6, 7), (6, 8)] [(8, 2)] [] lane11_7Cuts 16 32 = true :=
  by decide +kernel

theorem lane11_7Table : hardAll true 75 (0) [] = true :=
  by decide +kernel

theorem lane11_7Codes0 : codesOn true 75 (0) 0 8 lane11_7Cuts = true :=
  by decide +kernel

theorem lane11_7Codes : codes true 75 (0) lane11_7Cuts = true :=
  codes_all (n := 8) lane11_7Codes0 (by decide +kernel)

def lane11_8Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1365552, 1093908933, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(2696829, 1093447237, 1)]),
  ([], []),
  ([], [(3270297, 1093305164, 1)]),
  ([(1, .cols .cell .cell)], []),
  ([], []),
  ([], [])]

theorem lane11_8Sweep : slices ⟨90, 153, 319, 170, 13, 12, 283, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 9 0) 9 8 13 9 258303 6 2048 1536 9
  2048 [(6, 7), (6, 8)] [(8, 2)] [] lane11_8Cuts 0 16 = true :=
  by decide +kernel

theorem lane11_8Table : hardAll true 75 (0) [] = true :=
  by decide +kernel

theorem lane11_8Codes0 : codesOn true 75 (0) 0 3 lane11_8Cuts = true :=
  by decide +kernel

theorem lane11_8Codes : codes true 75 (0) lane11_8Cuts = true :=
  codes_all (n := 3) lane11_8Codes0 (by decide +kernel)

end AsIf.Trigamma
