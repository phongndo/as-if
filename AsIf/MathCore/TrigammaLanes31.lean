import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 31, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane5_3Cuts : Marks := [([(2, .cols .cell .cell), (3, .cols (.cols .cell .cell) .cell), (5, .cols .cell .cell), (8, .cols (.cols .cell .cell) .cell), (9, .cols .cell (.cols
  .cell .cell)), (11, .cols (.cols .cell .cell) .cell), (12, .cols .cell .cell), (13, .cols .cell .cell), (17, .cols .cell .cell), (49, .cols .cell
  .cell)], [])]

theorem lane5_3Sweep : slices ⟨90, 266, 551, 286, 16, 18, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 12 16 14 790527 2 32 1 15
  32768 [(2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12)] [(0, 6), (1, 4), (2, 4), (3, 4),
  (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (12, 4), (0, 1)] [] lane5_3Cuts 3 4 = true :=
  by decide +kernel

theorem lane5_3Table : hardAll true 69 (0) [] = true :=
  by decide +kernel

theorem lane5_3Codes0 : codesOn true 69 (0) 0 0 lane5_3Cuts = true :=
  by decide +kernel

theorem lane5_3Codes : codes true 69 (0) lane5_3Cuts = true :=
  codes_all (n := 0) lane5_3Codes0 (by decide +kernel)

def lane5_4Cuts : Marks := [([(2, .cols (.cols (.cols .cell .cell) .cell) .cell), (5, .cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols (.cols .cell (.cols .cell
  .cell)) .cell))), (6, .cols .cell .cell), (9, .cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)), (11, .cols (.cols .cell .cell) .cell),
  (12, .cols (.cols .cell .cell) (.cols .cell (.cols (.cols .cell .cell) .cell))), (13, .cols .cell .cell), (17, .cols (.cols (.cols .cell (.cols
  .cell .cell)) .cell) .cell), (21, .cols .cell .cell)], [(4463557, 1152016681, 10), (4465175, 1147299015, 8), (4999564, 1128605731, 4)])]

theorem lane5_4Sweep : slices ⟨90, 266, 551, 286, 16, 18, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 12 16 14 790527 2 32 1 15
  32768 [(2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12)] [(0, 6), (1, 4), (2, 4), (3, 4),
  (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (12, 4), (0, 1)] [] lane5_4Cuts 4 5 = true :=
  by decide +kernel

theorem lane5_4Table : hardAll true 69 (0) [] = true :=
  by decide +kernel

theorem lane5_4Codes0 : codesOn true 69 (0) 0 3 lane5_4Cuts = true :=
  by decide +kernel

theorem lane5_4Codes : codes true 69 (0) lane5_4Cuts = true :=
  codes_all (n := 3) lane5_4Codes0 (by decide +kernel)

def lane5_5Cuts : Marks := [([(2, .cols .cell .cell), (3, .cols (.cols (.cols .cell .cell) .cell) .cell), (4, .cols .cell .cell), (5, .cols (.cols .cell (.cols .cell .cell))
  .cell), (8, .cols .cell (.cols .cell .cell)), (9, .cols .cell (.cols .cell .cell)), (13, .cols (.cols .cell (.cols .cell .cell)) .cell), (15, .cols
  .cell .cell), (17, .cols .cell .cell), (23, .cols .cell .cell)], [(5772900, 1157819683, 11)])]

theorem lane5_5Sweep : slices ⟨90, 266, 551, 286, 16, 18, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 11 16 14 790527 2 32 1 15
  32768 [(2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4),
  (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (12, 4), (0, 1)] [] lane5_5Cuts 5 6 = true :=
  by decide +kernel

theorem lane5_5Table : hardAll true 69 (0) [] = true :=
  by decide +kernel

theorem lane5_5Codes0 : codesOn true 69 (0) 0 1 lane5_5Cuts = true :=
  by decide +kernel

theorem lane5_5Codes : codes true 69 (0) lane5_5Cuts = true :=
  codes_all (n := 1) lane5_5Codes0 (by decide +kernel)

def lane5_6Cuts : Marks := [([(3, .cols .cell (.cols .cell .cell)), (5, .cols .cell .cell), (7, .cols (.cols .cell .cell) .cell), (8, .cols (.cols (.cols (.cols (.cols (.cols
  .cell (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell)) .cell) .cell) .cell) .cell) .cell), (9, .cols .cell (.cols .cell .cell)), (11,
  .cols (.cols (.cols .cell .cell) .cell) .cell), (12, .cols (.cols .cell .cell) .cell), (13, .cols .cell .cell), (21, .cols .cell .cell)], [(6559461,
  1157265537, 11)])]

theorem lane5_6Sweep : slices ⟨90, 266, 551, 286, 16, 18, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 12 16 14 790527 2 32 1 15
  32768 [(2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12)] [(0, 6), (1, 4), (2, 4), (3, 4),
  (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (12, 4), (0, 1)] [] lane5_6Cuts 6 7 = true :=
  by decide +kernel

theorem lane5_6Table : hardAll true 69 (0) [] = true :=
  by decide +kernel

theorem lane5_6Codes0 : codesOn true 69 (0) 0 1 lane5_6Cuts = true :=
  by decide +kernel

theorem lane5_6Codes : codes true 69 (0) lane5_6Cuts = true :=
  codes_all (n := 1) lane5_6Codes0 (by decide +kernel)

def lane5_7Cuts : Marks := [([(2, .cols .cell .cell), (4, .cols .cell .cell), (5, .cols .cell .cell), (6, .cols .cell (.cols .cell .cell)), (7, .cols .cell .cell), (8, .cols
  .cell .cell), (9, .cols (.cols .cell .cell) .cell), (13, .cols .cell .cell), (16, .cols .cell (.cols (.cols .cell .cell) .cell)), (24, .cols .cell
  (.cols .cell (.cols .cell .cell))), (34, .cols .cell .cell)], [(7346307, 1155174449, 10), (7350378, 1143034402, 7), (7606214, 1166265930, 13),
  (7889239, 1122238534, 2), (8133470, 1152346652, 10)])]

theorem lane5_7Sweep : slices ⟨90, 266, 551, 286, 16, 18, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 12 16 14 790527 2 32 1 15
  32768 [(2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12)] [(0, 6), (1, 4), (2, 4), (3, 4),
  (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (12, 4), (0, 1)] [] lane5_7Cuts 7 8 = true :=
  by decide +kernel

theorem lane5_7Table : hardAll true 69 (0) [] = true :=
  by decide +kernel

theorem lane5_7Codes0 : codesOn true 69 (0) 0 5 lane5_7Cuts = true :=
  by decide +kernel

theorem lane5_7Codes : codes true 69 (0) lane5_7Cuts = true :=
  codes_all (n := 5) lane5_7Codes0 (by decide +kernel)

end AsIf.Trigamma
