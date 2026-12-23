import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 38, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane5_22Cuts : Marks := [([(37, .cols .cell .cell), (38, .cols .cell .cell), (41, .cols (.cols .cell .cell) .cell), (49, .cols (.cols .cell .cell) .cell), (50, .cols (.cols
  .cell .cell) .cell), (53, .cols .cell .cell), (55, .cols .cell .cell), (56, .cols .cell .cell)], [(2615201, 1155339858, 46)])]

theorem lane5_22Sweep : slices ⟨90, 266, 551, 286, 16, 18, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 12 16 14 790527 2 32
  229376 15 262144 [(2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12)] [(12, 4), (11, 4), (10,
  4), (9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane5_22Cuts 2 3 = true :=
  by decide +kernel

theorem lane5_22Table : hardAll true 69 (0) [] = true :=
  by decide +kernel

theorem lane5_22Codes0 : codesOn true 69 (0) 0 1 lane5_22Cuts = true :=
  by decide +kernel

theorem lane5_22Codes : codes true 69 (0) lane5_22Cuts = true :=
  codes_all (n := 1) lane5_22Codes0 (by decide +kernel)

def lane5_23Cuts : Marks := [([(35, .cols .cell .cell), (39, .cols .cell .cell), (41, .cols (.cols .cell .cell) .cell), (46, .cols .cell .cell), (49, .cols .cell .cell), (55,
  .cols .cell .cell), (56, .cols .cell .cell)], [])]

theorem lane5_23Sweep : slices ⟨90, 266, 551, 286, 16, 18, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 12 16 14 790527 2 32
  229376 15 262144 [(2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12)] [(12, 4), (11, 4), (10,
  4), (9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane5_23Cuts 3 4 = true :=
  by decide +kernel

theorem lane5_23Table : hardAll true 69 (0) [] = true :=
  by decide +kernel

theorem lane5_23Codes0 : codesOn true 69 (0) 0 0 lane5_23Cuts = true :=
  by decide +kernel

theorem lane5_23Codes : codes true 69 (0) lane5_23Cuts = true :=
  codes_all (n := 0) lane5_23Codes0 (by decide +kernel)

def lane5_24Cuts : Marks := [([(40, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell), (41, .cols .cell .cell), (42, .cols .cell .cell), (47, .cols .cell .cell), (48,
  .cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)), (49, .cols (.cols .cell .cell) .cell), (51, .cols .cell .cell), (52, .cols (.cols
  .cell .cell) .cell), (53, .cols .cell .cell), (55, .cols .cell .cell)], [(4448145, 1148847394, 48), (5240598, 1179532761, 40)])]

theorem lane5_24Sweep : slices ⟨90, 266, 551, 286, 16, 18, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 12 16 14 790527 2 32
  229376 15 262144 [(2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12)] [(12, 4), (11, 4), (10,
  4), (9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane5_24Cuts 4 5 = true :=
  by decide +kernel

theorem lane5_24Table : hardAll true 69 (0) [] = true :=
  by decide +kernel

theorem lane5_24Codes0 : codesOn true 69 (0) 0 2 lane5_24Cuts = true :=
  by decide +kernel

theorem lane5_24Codes : codes true 69 (0) lane5_24Cuts = true :=
  codes_all (n := 2) lane5_24Codes0 (by decide +kernel)

def lane5_25Cuts : Marks := [([(31, .cols .cell .cell), (46, .cols .cell .cell), (47, .cols .cell .cell), (51, .cols .cell .cell), (54, .cols .cell .cell), (56, .cols (.cols
  (.cols .cell .cell) .cell) .cell)], [(5481266, 1123689783, 53), (5759990, 1151803571, 47), (5999907, 1118153137, 55), (6011277, 1129747416, 52),
  (6022165, 1151898561, 46), (6275678, 1133226830, 51)])]

theorem lane5_25Sweep : slices ⟨90, 266, 551, 286, 16, 18, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 12 16 14 790527 2 32
  229376 15 262144 [(2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12)] [(12, 4), (11, 4), (10,
  4), (9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [5495673] lane5_25Cuts 5 6 = true :=
  by decide +kernel

theorem lane5_25Table : hardAll true 69 (0) [5495673] = true :=
  by decide +kernel

theorem lane5_25Codes0 : codesOn true 69 (0) 0 6 lane5_25Cuts = true :=
  by decide +kernel

theorem lane5_25Codes : codes true 69 (0) lane5_25Cuts = true :=
  codes_all (n := 6) lane5_25Codes0 (by decide +kernel)

def lane5_26Cuts : Marks := [([(36, .cols .cell .cell), (41, .cols .cell (.cols .cell .cell)), (46, .cols .cell .cell), (49, .cols (.cols .cell .cell) .cell), (51, .cols .cell
  .cell), (54, .cols .cell (.cols .cell .cell)), (56, .cols (.cols .cell .cell) .cell)], [(6810362, 1158970165, 45), (7077070, 1204328439, 34),
  (7310709, 1118211615, 55)])]

theorem lane5_26Sweep : slices ⟨90, 266, 551, 286, 16, 18, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 12 16 14 790527 2 32
  229376 15 262144 [(2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12)] [(12, 4), (11, 4), (10,
  4), (9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane5_26Cuts 6 7 = true :=
  by decide +kernel

theorem lane5_26Table : hardAll true 69 (0) [] = true :=
  by decide +kernel

theorem lane5_26Codes0 : codesOn true 69 (0) 0 3 lane5_26Cuts = true :=
  by decide +kernel

theorem lane5_26Codes : codes true 69 (0) lane5_26Cuts = true :=
  codes_all (n := 3) lane5_26Codes0 (by decide +kernel)

end AsIf.Trigamma
