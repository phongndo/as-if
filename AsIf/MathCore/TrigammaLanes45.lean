import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 45, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane6_22Cuts : Marks := [([(1, .cols .cell (.cols .cell .cell)), (4, .cols .cell .cell)], [(4436570, 1111205638, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))))], [(4821678, 1103906019, 2)]),
  ([(1, .cols .cell .cell), (2, .cols (.cols .cell (.cols .cell .cell)) .cell)], [(5737029, 1102351033, 3)]),
  ([(4, .cols .cell .cell)], [])]

theorem lane6_22Sweep : slices ⟨90, 198, 411, 216, 16, 17, 328, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 11 0) 11 12 16 11 397311 2 64 98304
  14 114688 [(2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12)] [(12, 4)] [] lane6_22Cuts 8 12 = true :=
  by decide +kernel

theorem lane6_22Table : hardAll true 70 (0) [] = true :=
  by decide +kernel

theorem lane6_22Codes0 : codesOn true 70 (0) 0 3 lane6_22Cuts = true :=
  by decide +kernel

theorem lane6_22Codes : codes true 70 (0) lane6_22Cuts = true :=
  codes_all (n := 3) lane6_22Codes0 (by decide +kernel)

def lane6_23Cuts : Marks := [([(1, .cols .cell .cell), (2, .cols .cell (.cols .cell .cell))], []),
  ([(1, .cols .cell .cell), (2, .cols .cell .cell)], []),
  ([(1, .cols .cell .cell), (4, .cols .cell .cell)], [(7572789, 1102855094, 3)]),
  ([(1, .cols .cell .cell), (2, .cols (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols .cell .cell))], [])]

theorem lane6_23Sweep : slices ⟨90, 198, 411, 216, 16, 17, 328, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 11 0) 11 12 16 11 397311 2 64 98304
  14 114688 [(2, 8), (2, 9), (2, 10), (2, 11), (2, 12)] [(12, 4)] [] lane6_23Cuts 12 16 = true :=
  by decide +kernel

theorem lane6_23Table : hardAll true 70 (0) [] = true :=
  by decide +kernel

theorem lane6_23Codes0 : codesOn true 70 (0) 0 1 lane6_23Cuts = true :=
  by decide +kernel

theorem lane6_23Codes : codes true 70 (0) lane6_23Cuts = true :=
  codes_all (n := 1) lane6_23Codes0 (by decide +kernel)

def lane6_24Cuts : Marks := [([(37, .cols (.cols .cell .cell) .cell), (40, .cols .cell (.cols .cell .cell)), (43, .cols .cell .cell), (45, .cols .cell (.cols .cell (.cols .cell
  (.cols .cell .cell)))), (47, .cols .cell .cell), (50, .cols .cell (.cols (.cols .cell .cell) .cell)), (52, .cols .cell .cell)], [(249104,
  1120976690, 50), (259175, 1156843296, 41), (1046451, 1164836111, 40)])]

theorem lane6_24Sweep : slices ⟨90, 266, 551, 286, 16, 17, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 11 16 14 919551 3 64
  114688 14 131072 [(3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11)] [(11, 4), (10, 4), (9, 4), (8,
  4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane6_24Cuts 0 1 = true :=
  by decide +kernel

theorem lane6_24Table : hardAll true 70 (0) [] = true :=
  by decide +kernel

theorem lane6_24Codes0 : codesOn true 70 (0) 0 3 lane6_24Cuts = true :=
  by decide +kernel

theorem lane6_24Codes : codes true 70 (0) lane6_24Cuts = true :=
  codes_all (n := 3) lane6_24Codes0 (by decide +kernel)

def lane6_25Cuts : Marks := [([(42, .cols (.cols .cell .cell) .cell), (44, .cols (.cols (.cols .cell .cell) .cell) .cell), (45, .cols .cell (.cols .cell .cell)), (48, .cols
  (.cols (.cols .cell .cell) .cell) .cell), (50, .cols .cell .cell), (51, .cols .cell .cell)], [])]

theorem lane6_25Sweep : slices ⟨90, 266, 551, 286, 16, 17, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 11 16 14 919551 3 64
  114688 14 131072 [(3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11)] [(11, 4), (10, 4), (9, 4), (8,
  4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane6_25Cuts 1 2 = true :=
  by decide +kernel

theorem lane6_25Table : hardAll true 70 (0) [] = true :=
  by decide +kernel

theorem lane6_25Codes0 : codesOn true 70 (0) 0 0 lane6_25Cuts = true :=
  by decide +kernel

theorem lane6_25Codes : codes true 70 (0) lane6_25Cuts = true :=
  codes_all (n := 0) lane6_25Codes0 (by decide +kernel)

def lane6_26Cuts : Marks := [([(37, .cols .cell .cell), (38, .cols .cell (.cols .cell .cell)), (41, .cols (.cols .cell .cell) .cell), (46, .cols (.cols .cell .cell) .cell), (47,
  .cols .cell .cell), (49, .cols .cell (.cols .cell .cell)), (51, .cols .cell .cell)], [])]

theorem lane6_26Sweep : slices ⟨90, 266, 551, 286, 16, 17, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 11 16 14 919551 3 64
  114688 14 131072 [(3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11)] [(11, 4), (10, 4), (9, 4), (8,
  4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane6_26Cuts 2 3 = true :=
  by decide +kernel

theorem lane6_26Table : hardAll true 70 (0) [] = true :=
  by decide +kernel

theorem lane6_26Codes0 : codesOn true 70 (0) 0 0 lane6_26Cuts = true :=
  by decide +kernel

theorem lane6_26Codes : codes true 70 (0) lane6_26Cuts = true :=
  codes_all (n := 0) lane6_26Codes0 (by decide +kernel)

def lane6_27Cuts : Marks := [([(42, .cols .cell (.cols (.cols .cell .cell) .cell)), (49, .cols .cell .cell)], [(3268463, 1132100169, 48), (3669943, 1246020768, 20), (3929140,
  1156308645, 41), (4060904, 1162236896, 40)])]

theorem lane6_27Sweep : slices ⟨90, 266, 551, 286, 16, 17, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 11 16 14 919551 3 64
  114688 14 131072 [(3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11)] [(11, 4), (10, 4), (9, 4), (8,
  4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane6_27Cuts 3 4 = true :=
  by decide +kernel

theorem lane6_27Table : hardAll true 70 (0) [] = true :=
  by decide +kernel

theorem lane6_27Codes0 : codesOn true 70 (0) 0 4 lane6_27Cuts = true :=
  by decide +kernel

theorem lane6_27Codes : codes true 70 (0) lane6_27Cuts = true :=
  codes_all (n := 4) lane6_27Codes0 (by decide +kernel)

end AsIf.Trigamma
