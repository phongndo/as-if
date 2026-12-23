import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 62, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane8_22Cuts : Marks := [([(31, .cols .cell .cell), (41, .cols .cell .cell), (42, .cols .cell .cell), (44, .cols (.cols .cell .cell) .cell)], [(2224296, 1116861086, 43),
  (2978358, 1119031476, 42)])]

theorem lane8_22Sweep : slices ⟨90, 266, 551, 286, 16, 15, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 9 16 14 1016319 5 256
  28672 12 32768 [(5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9)] [(9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3,
  4), (2, 4), (1, 4), (0, 8)] [] lane8_22Cuts 2 3 = true :=
  by decide +kernel

theorem lane8_22Table : hardAll true 72 (0) [] = true :=
  by decide +kernel

theorem lane8_22Codes0 : codesOn true 72 (0) 0 2 lane8_22Cuts = true :=
  by decide +kernel

theorem lane8_22Codes : codes true 72 (0) lane8_22Cuts = true :=
  codes_all (n := 2) lane8_22Codes0 (by decide +kernel)

def lane8_23Cuts : Marks := [([(20, .cols (.cols .cell .cell) .cell), (29, .cols .cell .cell), (33, .cols .cell .cell), (34, .cols .cell (.cols (.cols .cell .cell) .cell)), (37,
  .cols .cell (.cols .cell .cell)), (39, .cols .cell .cell), (40, .cols (.cols .cell .cell) (.cols .cell .cell)), (42, .cols (.cols .cell (.cols .cell
  (.cols .cell .cell))) (.cols .cell .cell)), (43, .cols .cell .cell), (44, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(3733515, 1132661465,
  39)])]

theorem lane8_23Sweep : slices ⟨90, 266, 551, 286, 16, 15, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 9 16 14 1016319 5 256
  28672 12 32768 [(5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9)] [(9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3,
  4), (2, 4), (1, 4), (0, 8)] [] lane8_23Cuts 3 4 = true :=
  by decide +kernel

theorem lane8_23Table : hardAll true 72 (0) [] = true :=
  by decide +kernel

theorem lane8_23Codes0 : codesOn true 72 (0) 0 1 lane8_23Cuts = true :=
  by decide +kernel

theorem lane8_23Codes : codes true 72 (0) lane8_23Cuts = true :=
  codes_all (n := 1) lane8_23Codes0 (by decide +kernel)

def lane8_24Cuts : Marks := [([(30, .cols .cell .cell), (32, .cols .cell (.cols .cell .cell)), (33, .cols (.cols .cell .cell) .cell), (36, .cols .cell (.cols .cell .cell)), (41,
  .cols .cell (.cols .cell (.cols .cell .cell))), (42, .cols (.cols .cell .cell) .cell), (43, .cols .cell .cell)], [(4487744, 1140419684, 37),
  (4947932, 1229604284, 16)])]

theorem lane8_24Sweep : slices ⟨90, 266, 551, 286, 16, 15, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 9 16 14 1016319 5 256
  28672 12 32768 [(5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9)] [(9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3,
  4), (2, 4), (1, 4), (0, 8)] [] lane8_24Cuts 4 5 = true :=
  by decide +kernel

theorem lane8_24Table : hardAll true 72 (0) [] = true :=
  by decide +kernel

theorem lane8_24Codes0 : codesOn true 72 (0) 0 2 lane8_24Cuts = true :=
  by decide +kernel

theorem lane8_24Codes : codes true 72 (0) lane8_24Cuts = true :=
  codes_all (n := 2) lane8_24Codes0 (by decide +kernel)

def lane8_25Cuts : Marks := [([(31, .cols .cell .cell), (32, .cols (.cols .cell (.cols .cell .cell)) .cell), (33, .cols .cell .cell), (37, .cols .cell .cell), (39, .cols .cell
  .cell), (41, .cols .cell .cell)], [(5337281, 1116978242, 43), (5665416, 1119574667, 42)])]

theorem lane8_25Sweep : slices ⟨90, 266, 551, 286, 16, 15, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 9 16 14 1016319 5 256
  28672 12 32768 [(5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9)] [(9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3,
  4), (2, 4), (1, 4), (0, 8)] [] lane8_25Cuts 5 6 = true :=
  by decide +kernel

theorem lane8_25Table : hardAll true 72 (0) [] = true :=
  by decide +kernel

theorem lane8_25Codes0 : codesOn true 72 (0) 0 2 lane8_25Cuts = true :=
  by decide +kernel

theorem lane8_25Codes : codes true 72 (0) lane8_25Cuts = true :=
  codes_all (n := 2) lane8_25Codes0 (by decide +kernel)

def lane8_26Cuts : Marks := [([(35, .cols .cell .cell), (36, .cols .cell (.cols .cell .cell)), (41, .cols .cell .cell), (42, .cols (.cols .cell .cell) .cell), (43, .cols .cell
  .cell), (44, .cols .cell .cell)], [(7307111, 1194536972, 24)])]

theorem lane8_26Sweep : slices ⟨90, 266, 551, 286, 16, 15, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 8 16 14 1016319 5 256
  28672 12 32768 [(5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8)] [(9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2,
  4), (1, 4), (0, 8)] [] lane8_26Cuts 6 7 = true :=
  by decide +kernel

theorem lane8_26Table : hardAll true 72 (0) [] = true :=
  by decide +kernel

theorem lane8_26Codes0 : codesOn true 72 (0) 0 1 lane8_26Cuts = true :=
  by decide +kernel

theorem lane8_26Codes : codes true 72 (0) lane8_26Cuts = true :=
  codes_all (n := 1) lane8_26Codes0 (by decide +kernel)

def lane8_27Cuts : Marks := [([(33, .cols (.cols .cell .cell) .cell), (35, .cols .cell .cell), (38, .cols .cell (.cols .cell .cell)), (41, .cols .cell .cell), (43, .cols .cell
  .cell), (44, .cols (.cols .cell .cell) .cell)], [(7369664, 1122045698, 42)])]

theorem lane8_27Sweep : slices ⟨90, 266, 551, 286, 16, 15, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 9 16 14 1016319 5 256
  28672 12 32768 [(5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9)] [(9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3,
  4), (2, 4), (1, 4), (0, 8)] [] lane8_27Cuts 7 8 = true :=
  by decide +kernel

theorem lane8_27Table : hardAll true 72 (0) [] = true :=
  by decide +kernel

theorem lane8_27Codes0 : codesOn true 72 (0) 0 1 lane8_27Cuts = true :=
  by decide +kernel

theorem lane8_27Codes : codes true 72 (0) lane8_27Cuts = true :=
  codes_all (n := 1) lane8_27Codes0 (by decide +kernel)

end AsIf.Trigamma
