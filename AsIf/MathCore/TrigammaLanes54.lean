import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 54, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane7_22Cuts : Marks := [([(35, .cols .cell .cell), (37, .cols (.cols .cell .cell) .cell), (43, .cols .cell .cell), (45, .cols .cell .cell)], [])]

theorem lane7_22Sweep : slices ⟨90, 266, 551, 286, 16, 16, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 10 16 14 984063 4 128
  57344 13 65536 [(4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10)] [(10, 4), (9, 4), (8, 4), (7, 4), (6, 4),
  (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane7_22Cuts 2 3 = true :=
  by decide +kernel

theorem lane7_22Table : hardAll true 71 (0) [] = true :=
  by decide +kernel

theorem lane7_22Codes0 : codesOn true 71 (0) 0 0 lane7_22Cuts = true :=
  by decide +kernel

theorem lane7_22Codes : codes true 71 (0) lane7_22Cuts = true :=
  codes_all (n := 0) lane7_22Codes0 (by decide +kernel)

def lane7_23Cuts : Marks := [([(30, .cols .cell (.cols .cell .cell)), (33, .cols (.cols .cell .cell) .cell), (37, .cols (.cols .cell .cell) .cell), (38, .cols .cell (.cols (.cols
  .cell .cell) .cell)), (41, .cols (.cols .cell .cell) .cell), (43, .cols .cell .cell), (46, .cols (.cols .cell .cell) (.cols (.cols .cell .cell)
  .cell)), (47, .cols .cell .cell)], [(3537754, 1161675741, 36), (3800815, 1197547371, 28)])]

theorem lane7_23Sweep : slices ⟨90, 266, 551, 286, 16, 16, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 10 16 14 984063 4 128
  57344 13 65536 [(4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10)] [(10, 4), (9, 4), (8, 4), (7, 4), (6, 4),
  (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane7_23Cuts 3 4 = true :=
  by decide +kernel

theorem lane7_23Table : hardAll true 71 (0) [] = true :=
  by decide +kernel

theorem lane7_23Codes0 : codesOn true 71 (0) 0 2 lane7_23Cuts = true :=
  by decide +kernel

theorem lane7_23Codes : codes true 71 (0) lane7_23Cuts = true :=
  codes_all (n := 2) lane7_23Codes0 (by decide +kernel)

def lane7_24Cuts : Marks := [([(31, .cols .cell .cell), (38, .cols .cell .cell), (40, .cols .cell (.cols .cell .cell)), (41, .cols (.cols .cell .cell) .cell), (46, .cols (.cols
  .cell (.cols .cell (.cols .cell .cell))) (.cols .cell .cell)), (48, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(4454105, 1145334475, 40),
  (4907596, 1117474639, 47)])]

theorem lane7_24Sweep : slices ⟨90, 266, 551, 286, 16, 16, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 10 16 14 984063 4 128
  57344 13 65536 [(4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10)] [(10, 4), (9, 4), (8, 4), (7, 4), (6, 4),
  (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane7_24Cuts 4 5 = true :=
  by decide +kernel

theorem lane7_24Table : hardAll true 71 (0) [] = true :=
  by decide +kernel

theorem lane7_24Codes0 : codesOn true 71 (0) 0 2 lane7_24Cuts = true :=
  by decide +kernel

theorem lane7_24Codes : codes true 71 (0) lane7_24Cuts = true :=
  codes_all (n := 2) lane7_24Codes0 (by decide +kernel)

def lane7_25Cuts : Marks := [([(29, .cols .cell .cell), (31, .cols .cell .cell), (41, .cols .cell (.cols .cell (.cols .cell .cell))), (45, .cols .cell .cell), (47, .cols .cell
  .cell), (48, .cols .cell .cell)], [(5635324, 1172393576, 34), (6024936, 1130600993, 44)])]

theorem lane7_25Sweep : slices ⟨90, 266, 551, 286, 16, 16, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 10 16 14 984063 4 128
  57344 13 65536 [(4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10)] [(10, 4), (9, 4), (8, 4), (7, 4), (6, 4),
  (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane7_25Cuts 5 6 = true :=
  by decide +kernel

theorem lane7_25Table : hardAll true 71 (0) [] = true :=
  by decide +kernel

theorem lane7_25Codes0 : codesOn true 71 (0) 0 2 lane7_25Cuts = true :=
  by decide +kernel

theorem lane7_25Codes : codes true 71 (0) lane7_25Cuts = true :=
  codes_all (n := 2) lane7_25Codes0 (by decide +kernel)

def lane7_26Cuts : Marks := [([(21, .cols .cell .cell), (39, .cols .cell .cell), (42, .cols (.cols .cell .cell) .cell), (45, .cols .cell .cell), (47, .cols .cell .cell)],
  [(6420939, 1154812474, 38), (6486138, 1150362646, 39), (6944139, 1142335447, 41), (7269372, 1126623483, 45)])]

theorem lane7_26Sweep : slices ⟨90, 266, 551, 286, 16, 16, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 10 16 14 984063 4 128
  57344 13 65536 [(4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10)] [(10, 4), (9, 4), (8, 4), (7, 4), (6, 4),
  (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane7_26Cuts 6 7 = true :=
  by decide +kernel

theorem lane7_26Table : hardAll true 71 (0) [] = true :=
  by decide +kernel

theorem lane7_26Codes0 : codesOn true 71 (0) 0 4 lane7_26Cuts = true :=
  by decide +kernel

theorem lane7_26Codes : codes true 71 (0) lane7_26Cuts = true :=
  codes_all (n := 4) lane7_26Codes0 (by decide +kernel)

def lane7_27Cuts : Marks := [([(37, .cols .cell .cell), (39, .cols .cell .cell), (41, .cols .cell (.cols .cell (.cols .cell .cell))), (42, .cols .cell (.cols (.cols .cell .cell)
  .cell)), (45, .cols .cell .cell), (46, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell), (47, .cols .cell .cell), (48, .cols (.cols
  .cell .cell) .cell)], [(7856807, 1117711753, 47), (7925974, 1133520859, 43)])]

theorem lane7_27Sweep : slices ⟨90, 266, 551, 286, 16, 16, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 9 16 14 984063 4 128 57344
  13 65536 [(4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9)] [(10, 4), (9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4),
  (3, 4), (2, 4), (1, 4), (0, 8)] [] lane7_27Cuts 7 8 = true :=
  by decide +kernel

theorem lane7_27Table : hardAll true 71 (0) [] = true :=
  by decide +kernel

theorem lane7_27Codes0 : codesOn true 71 (0) 0 2 lane7_27Cuts = true :=
  by decide +kernel

theorem lane7_27Codes : codes true 71 (0) lane7_27Cuts = true :=
  codes_all (n := 2) lane7_27Codes0 (by decide +kernel)

end AsIf.Trigamma
