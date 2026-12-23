import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 71, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane10_0Cuts : Marks := [([(4, .cols .cell .cell), (5, .cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)), (6, .cols .cell (.cols .cell .cell)), (7, .cols .cell
  .cell), (8, .cols .cell .cell), (9, .cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)), (13, .cols .cell .cell), (15, .cols .cell .cell),
  (17, .cols .cell .cell), (21, .cols .cell (.cols .cell .cell))], [])]

theorem lane10_0Sweep : slices ⟨90, 266, 551, 286, 16, 13, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 7 16 14 1040511 7 1024 1
  10 1024 [(7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6), (7, 7)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (0, 1)] []
  lane10_0Cuts 0 1 = true :=
  by decide +kernel

theorem lane10_0Table : hardAll true 74 (0) [] = true :=
  by decide +kernel

theorem lane10_0Codes0 : codesOn true 74 (0) 0 0 lane10_0Cuts = true :=
  by decide +kernel

theorem lane10_0Codes : codes true 74 (0) lane10_0Cuts = true :=
  codes_all (n := 0) lane10_0Codes0 (by decide +kernel)

def lane10_1Cuts : Marks := [([(2, .cols .cell .cell), (3, .cols (.cols .cell .cell) .cell), (5, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols .cell .cell), (13, .cols
  .cell .cell), (16, .cols .cell (.cols .cell .cell)), (25, .cols (.cols .cell .cell) .cell)], [(1261804, 1150748327, 9), (2056439, 1149888741, 9)])]

theorem lane10_1Sweep : slices ⟨90, 266, 551, 286, 16, 13, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 7 16 14 1040511 7 1024 1
  10 1024 [(7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6), (7, 7)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (0, 1)] []
  lane10_1Cuts 1 2 = true :=
  by decide +kernel

theorem lane10_1Table : hardAll true 74 (0) [] = true :=
  by decide +kernel

theorem lane10_1Codes0 : codesOn true 74 (0) 0 2 lane10_1Cuts = true :=
  by decide +kernel

theorem lane10_1Codes : codes true 74 (0) lane10_1Cuts = true :=
  codes_all (n := 2) lane10_1Codes0 (by decide +kernel)

def lane10_2Cuts : Marks := [([(2, .cols .cell .cell), (4, .cols .cell .cell), (5, .cols .cell .cell), (6, .cols .cell (.cols .cell .cell)), (7, .cols (.cols .cell .cell) .cell),
  (9, .cols (.cols .cell .cell) (.cols .cell .cell)), (13, .cols (.cols .cell .cell) .cell), (14, .cols .cell .cell), (17, .cols .cell .cell), (19,
  .cols .cell .cell)], [(2409035, 1128666529, 4), (2712541, 1116732911, 1), (2752639, 1166155875, 12)])]

theorem lane10_2Sweep : slices ⟨90, 266, 551, 286, 16, 13, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 7 16 14 1040511 7 1024 1
  10 1024 [(7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6), (7, 7)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (0, 1)] []
  lane10_2Cuts 2 3 = true :=
  by decide +kernel

theorem lane10_2Table : hardAll true 74 (0) [] = true :=
  by decide +kernel

theorem lane10_2Codes0 : codesOn true 74 (0) 0 3 lane10_2Cuts = true :=
  by decide +kernel

theorem lane10_2Codes : codes true 74 (0) lane10_2Cuts = true :=
  codes_all (n := 3) lane10_2Codes0 (by decide +kernel)

def lane10_3Cuts : Marks := [([(5, .cols .cell .cell), (8, .cols .cell (.cols .cell .cell)), (9, .cols .cell .cell), (10, .cols .cell (.cols .cell .cell)), (13, .cols .cell
  .cell), (14, .cols .cell .cell), (17, .cols .cell .cell), (24, .cols .cell .cell)], [(3375406, 1144571635, 8), (3391714, 1151641159, 9), (4186255,
  1162694896, 12)])]

theorem lane10_3Sweep : slices ⟨90, 266, 551, 286, 16, 13, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 7 16 14 1040511 7 1024 1
  10 1024 [(7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6), (7, 7)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (0, 1)] []
  lane10_3Cuts 3 4 = true :=
  by decide +kernel

theorem lane10_3Table : hardAll true 74 (0) [] = true :=
  by decide +kernel

theorem lane10_3Codes0 : codesOn true 74 (0) 0 3 lane10_3Cuts = true :=
  by decide +kernel

theorem lane10_3Codes : codes true 74 (0) lane10_3Cuts = true :=
  codes_all (n := 3) lane10_3Codes0 (by decide +kernel)

def lane10_4Cuts : Marks := [([(3, .cols .cell .cell), (5, .cols .cell .cell), (6, .cols .cell .cell), (7, .cols .cell .cell), (9, .cols (.cols .cell .cell) (.cols .cell .cell)),
  (12, .cols .cell .cell), (13, .cols .cell .cell), (14, .cols .cell .cell), (15, .cols .cell .cell), (17, .cols .cell .cell), (27, .cols .cell
  .cell)], [(4333714, 1162148157, 12), (4431978, 1169866661, 14), (4481089, 1182284845, 16), (4874912, 1125642477, 3)])]

theorem lane10_4Sweep : slices ⟨90, 266, 551, 286, 16, 13, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 7 16 14 1040511 7 1024 1
  10 1024 [(7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6), (7, 7)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (0, 1)] []
  lane10_4Cuts 4 5 = true :=
  by decide +kernel

theorem lane10_4Table : hardAll true 74 (0) [] = true :=
  by decide +kernel

theorem lane10_4Codes0 : codesOn true 74 (0) 0 4 lane10_4Cuts = true :=
  by decide +kernel

theorem lane10_4Codes : codes true 74 (0) lane10_4Cuts = true :=
  codes_all (n := 4) lane10_4Codes0 (by decide +kernel)

def lane10_5Cuts : Marks := [([(3, .cols .cell .cell), (4, .cols .cell .cell), (5, .cols .cell .cell), (8, .cols .cell (.cols .cell .cell)), (9, .cols .cell .cell), (11, .cols
  .cell .cell), (13, .cols .cell .cell), (14, .cols .cell .cell), (17, .cols .cell .cell)], [])]

theorem lane10_5Sweep : slices ⟨90, 266, 551, 286, 16, 13, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 7 16 14 1040511 7 1024 1
  10 1024 [(7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6), (7, 7)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (0, 1)] []
  lane10_5Cuts 5 6 = true :=
  by decide +kernel

theorem lane10_5Table : hardAll true 74 (0) [] = true :=
  by decide +kernel

theorem lane10_5Codes0 : codesOn true 74 (0) 0 0 lane10_5Cuts = true :=
  by decide +kernel

theorem lane10_5Codes : codes true 74 (0) lane10_5Cuts = true :=
  codes_all (n := 0) lane10_5Codes0 (by decide +kernel)

end AsIf.Trigamma
