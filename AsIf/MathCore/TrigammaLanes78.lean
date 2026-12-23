import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 78, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane10_22Cuts : Marks := [([(33, .cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))))), (35, .cols .cell .cell), (36, .cols .cell .cell)],
  [(2817900, 1161801987, 24)])]

theorem lane10_22Sweep : slices ⟨90, 266, 551, 286, 16, 13, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 7 16 14 1040511 7 1024
  7168 10 8192 [(7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6), (7, 7)] [(7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] []
  lane10_22Cuts 2 3 = true :=
  by decide +kernel

theorem lane10_22Table : hardAll true 74 (0) [] = true :=
  by decide +kernel

theorem lane10_22Codes0 : codesOn true 74 (0) 0 1 lane10_22Cuts = true :=
  by decide +kernel

theorem lane10_22Codes : codes true 74 (0) lane10_22Cuts = true :=
  codes_all (n := 1) lane10_22Codes0 (by decide +kernel)

def lane10_23Cuts : Marks := [([(13, .cols .cell .cell), (21, .cols .cell .cell), (27, .cols .cell .cell), (28, .cols .cell (.cols .cell .cell)), (29, .cols (.cols .cell .cell)
  .cell), (31, .cols .cell .cell), (33, .cols .cell .cell), (34, .cols (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)) .cell)],
  [(3931740, 1136647933, 30)])]

theorem lane10_23Sweep : slices ⟨90, 266, 551, 286, 16, 13, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 7 16 14 1040511 7 1024
  7168 10 8192 [(7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6), (7, 7)] [(7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] []
  lane10_23Cuts 3 4 = true :=
  by decide +kernel

theorem lane10_23Table : hardAll true 74 (0) [] = true :=
  by decide +kernel

theorem lane10_23Codes0 : codesOn true 74 (0) 0 1 lane10_23Cuts = true :=
  by decide +kernel

theorem lane10_23Codes : codes true 74 (0) lane10_23Cuts = true :=
  codes_all (n := 1) lane10_23Codes0 (by decide +kernel)

def lane10_24Cuts : Marks := [([(10, .cols .cell .cell), (21, .cols .cell .cell), (23, .cols .cell .cell), (24, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell), (25,
  .cols .cell .cell), (27, .cols .cell .cell), (29, .cols .cell .cell), (35, .cols .cell .cell)], [(4480959, 1182284845, 20), (4979891, 1120055622,
  34)])]

theorem lane10_24Sweep : slices ⟨90, 266, 551, 286, 16, 13, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 7 16 14 1040511 7 1024
  7168 10 8192 [(7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6), (7, 7)] [(7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] []
  lane10_24Cuts 4 5 = true :=
  by decide +kernel

theorem lane10_24Table : hardAll true 74 (0) [] = true :=
  by decide +kernel

theorem lane10_24Codes0 : codesOn true 74 (0) 0 2 lane10_24Cuts = true :=
  by decide +kernel

theorem lane10_24Codes : codes true 74 (0) lane10_24Cuts = true :=
  codes_all (n := 2) lane10_24Codes0 (by decide +kernel)

def lane10_25Cuts : Marks := [([(21, .cols .cell .cell), (24, .cols .cell (.cols .cell .cell)), (29, .cols .cell .cell), (33, .cols .cell .cell)], [(5536881, 1118336833, 35),
  (5898028, 1153109688, 26), (6004557, 1157831725, 25)])]

theorem lane10_25Sweep : slices ⟨90, 266, 551, 286, 16, 13, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 7 16 14 1040511 7 1024
  7168 10 8192 [(7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6), (7, 7)] [(7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] []
  lane10_25Cuts 5 6 = true :=
  by decide +kernel

theorem lane10_25Table : hardAll true 74 (0) [] = true :=
  by decide +kernel

theorem lane10_25Codes0 : codesOn true 74 (0) 0 3 lane10_25Cuts = true :=
  by decide +kernel

theorem lane10_25Codes : codes true 74 (0) lane10_25Cuts = true :=
  codes_all (n := 3) lane10_25Codes0 (by decide +kernel)

def lane10_26Cuts : Marks := [([(28, .cols .cell (.cols .cell .cell)), (30, .cols (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)) .cell), (31, .cols .cell .cell),
  (35, .cols .cell .cell)], [(7085178, 1118549186, 35)])]

theorem lane10_26Sweep : slices ⟨90, 266, 551, 286, 16, 13, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 7 16 14 1040511 7 1024
  7168 10 8192 [(7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6), (7, 7)] [(7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] []
  lane10_26Cuts 6 7 = true :=
  by decide +kernel

theorem lane10_26Table : hardAll true 74 (0) [] = true :=
  by decide +kernel

theorem lane10_26Codes0 : codesOn true 74 (0) 0 1 lane10_26Cuts = true :=
  by decide +kernel

theorem lane10_26Codes : codes true 74 (0) lane10_26Cuts = true :=
  codes_all (n := 1) lane10_26Codes0 (by decide +kernel)

def lane10_27Cuts : Marks := [([(22, .cols .cell (.cols .cell .cell)), (23, .cols .cell .cell), (28, .cols (.cols .cell .cell) .cell), (29, .cols .cell .cell), (32, .cols (.cols
  (.cols .cell .cell) .cell) .cell), (35, .cols .cell .cell), (36, .cols .cell .cell)], [(7839689, 1185765396, 18), (8183501, 1144182153, 28),
  (8216112, 1134395897, 31)])]

theorem lane10_27Sweep : slices ⟨90, 266, 551, 286, 16, 13, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 7 16 14 1040511 7 1024
  7168 10 8192 [(7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6), (7, 7)] [(7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] []
  lane10_27Cuts 7 8 = true :=
  by decide +kernel

theorem lane10_27Table : hardAll true 74 (0) [] = true :=
  by decide +kernel

theorem lane10_27Codes0 : codesOn true 74 (0) 0 3 lane10_27Cuts = true :=
  by decide +kernel

theorem lane10_27Codes : codes true 74 (0) lane10_27Cuts = true :=
  codes_all (n := 3) lane10_27Codes0 (by decide +kernel)

end AsIf.Trigamma
