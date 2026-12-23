import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 39, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane5_27Cuts : Marks := [([(24, .cols (.cols .cell .cell) .cell), (34, .cols .cell .cell), (46, .cols .cell .cell), (47, .cols .cell .cell), (49, .cols (.cols .cell .cell)
  .cell), (52, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell), (54, .cols .cell (.cols .cell .cell)), (56, .cols .cell .cell)],
  [(8365061, 1123977345, 53)])]

theorem lane5_27Sweep : slices ⟨90, 266, 551, 286, 16, 18, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 12 16 14 790527 2 32
  229376 15 262144 [(2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12)] [(12, 4), (11, 4), (10,
  4), (9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane5_27Cuts 7 8 = true :=
  by decide +kernel

theorem lane5_27Table : hardAll true 69 (0) [] = true :=
  by decide +kernel

theorem lane5_27Codes0 : codesOn true 69 (0) 0 1 lane5_27Cuts = true :=
  by decide +kernel

theorem lane5_27Codes : codes true 69 (0) lane5_27Cuts = true :=
  codes_all (n := 1) lane5_27Codes0 (by decide +kernel)

def lane6_0Cuts : Marks := [([(2, .cols .cell .cell), (4, .cols .cell .cell), (5, .cols .cell .cell), (6, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols .cell .cell),
  (10, .cols .cell (.cols .cell .cell)), (13, .cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))), (14, .cols .cell .cell), (16, .cols (.cols
  .cell .cell) .cell), (17, .cols .cell .cell), (21, .cols (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell) .cell) .cell), (25,
  .cols .cell .cell)], [(145196, 1119023466, 2), (264785, 1159341602, 11), (276021, 1119428550, 2), (918568, 1181559350, 16)])]

theorem lane6_0Sweep : slices ⟨90, 266, 551, 286, 16, 17, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 11 16 14 919551 3 64 1 14
  16384 [(3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4),
  (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (0, 1)] [525534] lane6_0Cuts 0 1 = true :=
  by decide +kernel

theorem lane6_0Table : hardAll true 70 (0) [525534] = true :=
  by decide +kernel

theorem lane6_0Codes0 : codesOn true 70 (0) 0 4 lane6_0Cuts = true :=
  by decide +kernel

theorem lane6_0Codes : codes true 70 (0) lane6_0Cuts = true :=
  codes_all (n := 4) lane6_0Codes0 (by decide +kernel)

def lane6_1Cuts : Marks := [([(2, .cols .cell .cell), (3, .cols (.cols .cell .cell) .cell), (5, .cols .cell .cell), (6, .cols .cell (.cols .cell .cell)), (7, .cols .cell .cell),
  (9, .cols .cell .cell), (12, .cols (.cols .cell .cell) .cell), (13, .cols .cell .cell), (15, .cols (.cols .cell .cell) .cell), (21, .cols .cell
  .cell)], [(1313431, 1158827331, 11), (1447941, 1139070149, 6)])]

theorem lane6_1Sweep : slices ⟨90, 266, 551, 286, 16, 17, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 11 16 14 919551 3 64 1 14
  16384 [(3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4),
  (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (0, 1)] [] lane6_1Cuts 1 2 = true :=
  by decide +kernel

theorem lane6_1Table : hardAll true 70 (0) [] = true :=
  by decide +kernel

theorem lane6_1Codes0 : codesOn true 70 (0) 0 2 lane6_1Cuts = true :=
  by decide +kernel

theorem lane6_1Codes : codes true 70 (0) lane6_1Cuts = true :=
  codes_all (n := 2) lane6_1Codes0 (by decide +kernel)

def lane6_2Cuts : Marks := [([(2, .cols .cell .cell), (5, .cols .cell .cell), (6, .cols .cell .cell), (8, .cols (.cols .cell .cell) .cell), (9, .cols .cell .cell), (12, .cols
  (.cols .cell .cell) .cell), (18, .cols .cell .cell), (19, .cols .cell (.cols .cell .cell)), (21, .cols .cell .cell), (23, .cols (.cols .cell .cell)
  .cell)], [(2105883, 1130671262, 4), (2369333, 1127078336, 4)])]

theorem lane6_2Sweep : slices ⟨90, 266, 551, 286, 16, 17, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 11 16 14 919551 3 64 1 14
  16384 [(3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4),
  (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (0, 1)] [] lane6_2Cuts 2 3 = true :=
  by decide +kernel

theorem lane6_2Table : hardAll true 70 (0) [] = true :=
  by decide +kernel

theorem lane6_2Codes0 : codesOn true 70 (0) 0 2 lane6_2Cuts = true :=
  by decide +kernel

theorem lane6_2Codes : codes true 70 (0) lane6_2Cuts = true :=
  codes_all (n := 2) lane6_2Codes0 (by decide +kernel)

def lane6_3Cuts : Marks := [([(3, .cols (.cols .cell .cell) .cell), (4, .cols .cell .cell), (5, .cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell), (9, .cols (.cols
  .cell .cell) .cell), (11, .cols .cell .cell), (13, .cols .cell .cell), (21, .cols .cell .cell), (29, .cols .cell .cell)], [(3286604, 1127615815, 4),
  (3413388, 1141767044, 7), (3670089, 1246020768, 32), (3815957, 1117922366, 1)])]

theorem lane6_3Sweep : slices ⟨90, 266, 551, 286, 16, 17, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 11 16 14 919551 3 64 1 14
  16384 [(3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4),
  (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (0, 1)] [] lane6_3Cuts 3 4 = true :=
  by decide +kernel

theorem lane6_3Table : hardAll true 70 (0) [] = true :=
  by decide +kernel

theorem lane6_3Codes0 : codesOn true 70 (0) 0 4 lane6_3Cuts = true :=
  by decide +kernel

theorem lane6_3Codes : codes true 70 (0) lane6_3Cuts = true :=
  codes_all (n := 4) lane6_3Codes0 (by decide +kernel)

end AsIf.Trigamma
