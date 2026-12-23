import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 63, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane9_0Cuts : Marks := [([(2, .cols .cell .cell), (5, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols (.cols .cell .cell) (.cols .cell .cell)), (13, .cols .cell
  .cell), (17, .cols (.cols .cell (.cols .cell .cell)) .cell)], [(655719, 1157783993, 11)])]

theorem lane9_0Sweep : slices ⟨90, 266, 551, 286, 16, 14, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 8 16 14 1032447 6 512 1 11
  2048 [(6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7), (6, 8)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8,
  4), (0, 1)] [] lane9_0Cuts 0 1 = true :=
  by decide +kernel

theorem lane9_0Table : hardAll true 73 (0) [] = true :=
  by decide +kernel

theorem lane9_0Codes0 : codesOn true 73 (0) 0 1 lane9_0Cuts = true :=
  by decide +kernel

theorem lane9_0Codes : codes true 73 (0) lane9_0Cuts = true :=
  codes_all (n := 1) lane9_0Codes0 (by decide +kernel)

def lane9_1Cuts : Marks := [([(5, .cols .cell .cell), (6, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell), (11,
  .cols (.cols .cell .cell) .cell), (13, .cols .cell .cell)], [(1459637, 1124145536, 3), (1573586, 1140953111, 7), (2080998, 1168027001, 13)])]

theorem lane9_1Sweep : slices ⟨90, 266, 551, 286, 16, 14, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 8 16 14 1032447 6 512 1 11
  2048 [(6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7), (6, 8)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8,
  4), (0, 1)] [] lane9_1Cuts 1 2 = true :=
  by decide +kernel

theorem lane9_1Table : hardAll true 73 (0) [] = true :=
  by decide +kernel

theorem lane9_1Codes0 : codesOn true 73 (0) 0 3 lane9_1Cuts = true :=
  by decide +kernel

theorem lane9_1Codes : codes true 73 (0) lane9_1Cuts = true :=
  codes_all (n := 3) lane9_1Codes0 (by decide +kernel)

def lane9_2Cuts : Marks := [([(2, .cols .cell .cell), (3, .cols (.cols .cell .cell) .cell), (4, .cols .cell .cell), (5, .cols .cell .cell), (6, .cols .cell .cell), (8, .cols
  .cell (.cols .cell .cell)), (9, .cols .cell (.cols .cell .cell)), (11, .cols .cell .cell), (12, .cols (.cols .cell .cell) .cell), (13, .cols (.cols
  .cell (.cols .cell .cell)) (.cols .cell .cell)), (21, .cols .cell .cell)], [])]

theorem lane9_2Sweep : slices ⟨90, 266, 551, 286, 16, 14, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 7 16 14 1032447 6 512 1 11
  2048 [(6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (0,
  1)] [] lane9_2Cuts 2 3 = true :=
  by decide +kernel

theorem lane9_2Table : hardAll true 73 (0) [] = true :=
  by decide +kernel

theorem lane9_2Codes0 : codesOn true 73 (0) 0 0 lane9_2Cuts = true :=
  by decide +kernel

theorem lane9_2Codes : codes true 73 (0) lane9_2Cuts = true :=
  codes_all (n := 0) lane9_2Codes0 (by decide +kernel)

def lane9_3Cuts : Marks := [([(3, .cols .cell .cell), (5, .cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell), (8, .cols .cell (.cols .cell (.cols (.cols .cell .cell)
  .cell))), (9, .cols .cell .cell), (12, .cols (.cols .cell .cell) (.cols .cell .cell)), (13, .cols .cell (.cols .cell .cell)), (17, .cols .cell
  (.cols .cell .cell)), (20, .cols .cell .cell), (21, .cols (.cols .cell .cell) .cell), (25, .cols (.cols .cell .cell) .cell)], [(3244333, 1161388531,
  12)])]

theorem lane9_3Sweep : slices ⟨90, 266, 551, 286, 16, 14, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 8 16 14 1032447 6 512 1 11
  2048 [(6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7), (6, 8)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8,
  4), (0, 1)] [] lane9_3Cuts 3 4 = true :=
  by decide +kernel

theorem lane9_3Table : hardAll true 73 (0) [] = true :=
  by decide +kernel

theorem lane9_3Codes0 : codesOn true 73 (0) 0 1 lane9_3Cuts = true :=
  by decide +kernel

theorem lane9_3Codes : codes true 73 (0) lane9_3Cuts = true :=
  codes_all (n := 1) lane9_3Codes0 (by decide +kernel)

def lane9_4Cuts : Marks := [([(3, .cols .cell .cell), (4, .cols .cell .cell), (5, .cols .cell .cell), (8, .cols (.cols .cell .cell) .cell), (9, .cols .cell .cell), (11, .cols
  .cell .cell), (12, .cols (.cols .cell .cell) (.cols .cell (.cols (.cols .cell .cell) .cell))), (13, .cols .cell .cell), (18, .cols .cell .cell)],
  [(4261254, 1124702341, 3), (4456511, 1199839783, 20), (4687851, 1116303971, 1), (4899450, 1143457733, 8), (5063191, 1147881772, 8)])]

theorem lane9_4Sweep : slices ⟨90, 266, 551, 286, 16, 14, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 8 16 14 1032447 6 512 1 11
  2048 [(6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7), (6, 8)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8,
  4), (0, 1)] [4768797] lane9_4Cuts 4 5 = true :=
  by decide +kernel

theorem lane9_4Table : hardAll true 73 (0) [4768797] = true :=
  by decide +kernel

theorem lane9_4Codes0 : codesOn true 73 (0) 0 5 lane9_4Cuts = true :=
  by decide +kernel

theorem lane9_4Codes : codes true 73 (0) lane9_4Cuts = true :=
  codes_all (n := 5) lane9_4Codes0 (by decide +kernel)

def lane9_5Cuts : Marks := [([(2, .cols .cell .cell), (3, .cols (.cols .cell .cell) .cell), (5, .cols .cell .cell), (6, .cols .cell .cell), (7, .cols (.cols .cell .cell) .cell),
  (8, .cols .cell .cell), (9, .cols .cell .cell), (11, .cols .cell .cell), (13, .cols (.cols .cell (.cols .cell .cell)) .cell), (14, .cols .cell
  .cell), (16, .cols (.cols .cell .cell) .cell), (24, .cols .cell .cell)], [(5473811, 1122285959, 2), (5719637, 1121125874, 2), (5752202, 1124652799,
  3), (5865676, 1170844844, 14), (5981963, 1118561090, 1)])]

theorem lane9_5Sweep : slices ⟨90, 266, 551, 286, 16, 14, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 8 16 14 1032447 6 512 1 11
  2048 [(6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7), (6, 8)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8,
  4), (0, 1)] [] lane9_5Cuts 5 6 = true :=
  by decide +kernel

theorem lane9_5Table : hardAll true 73 (0) [] = true :=
  by decide +kernel

theorem lane9_5Codes0 : codesOn true 73 (0) 0 5 lane9_5Cuts = true :=
  by decide +kernel

theorem lane9_5Codes : codes true 73 (0) lane9_5Cuts = true :=
  codes_all (n := 5) lane9_5Codes0 (by decide +kernel)

end AsIf.Trigamma
