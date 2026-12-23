import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 70, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane9_22Cuts : Marks := [([(15, .cols .cell .cell), (21, .cols .cell .cell), (30, .cols .cell (.cols (.cols .cell .cell) .cell)), (33, .cols .cell .cell), (36, .cols (.cols
  .cell .cell) .cell), (38, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell), (40, .cols .cell .cell)], [])]

theorem lane9_22Sweep : slices ⟨90, 266, 551, 286, 16, 14, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 8 16 14 1032447 6 512
  14336 11 16384 [(6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7), (6, 8)] [(8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1,
  4), (0, 8)] [] lane9_22Cuts 2 3 = true :=
  by decide +kernel

theorem lane9_22Table : hardAll true 73 (0) [] = true :=
  by decide +kernel

theorem lane9_22Codes0 : codesOn true 73 (0) 0 0 lane9_22Cuts = true :=
  by decide +kernel

theorem lane9_22Codes : codes true 73 (0) lane9_22Cuts = true :=
  codes_all (n := 0) lane9_22Codes0 (by decide +kernel)

def lane9_23Cuts : Marks := [([(16, .cols .cell .cell), (22, .cols .cell (.cols .cell .cell)), (27, .cols .cell .cell), (32, .cols (.cols .cell .cell) .cell), (33, .cols .cell
  .cell), (35, .cols .cell .cell), (37, .cols .cell .cell), (40, .cols (.cols .cell .cell) .cell)], [(3964018, 1134803908, 35)])]

theorem lane9_23Sweep : slices ⟨90, 266, 551, 286, 16, 14, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 8 16 14 1032447 6 512
  14336 11 16384 [(6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7), (6, 8)] [(8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1,
  4), (0, 8)] [] lane9_23Cuts 3 4 = true :=
  by decide +kernel

theorem lane9_23Table : hardAll true 73 (0) [] = true :=
  by decide +kernel

theorem lane9_23Codes0 : codesOn true 73 (0) 0 1 lane9_23Cuts = true :=
  by decide +kernel

theorem lane9_23Codes : codes true 73 (0) lane9_23Cuts = true :=
  codes_all (n := 1) lane9_23Codes0 (by decide +kernel)

def lane9_24Cuts : Marks := [([(24, .cols .cell (.cols .cell .cell)), (31, .cols .cell .cell), (33, .cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))), (35, .cols .cell
  .cell), (36, .cols (.cols (.cols .cell .cell) .cell) .cell), (39, .cols .cell .cell)], [(4456385, 1199839783, 19), (4751169, 1172704289, 25),
  (4767401, 1158598472, 29), (4897963, 1136270851, 34)])]

theorem lane9_24Sweep : slices ⟨90, 266, 551, 286, 16, 14, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 8 16 14 1032447 6 512
  14336 11 16384 [(6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7), (6, 8)] [(8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1,
  4), (0, 8)] [] lane9_24Cuts 4 5 = true :=
  by decide +kernel

theorem lane9_24Table : hardAll true 73 (0) [] = true :=
  by decide +kernel

theorem lane9_24Codes0 : codesOn true 73 (0) 0 4 lane9_24Cuts = true :=
  by decide +kernel

theorem lane9_24Codes : codes true 73 (0) lane9_24Cuts = true :=
  codes_all (n := 4) lane9_24Codes0 (by decide +kernel)

def lane9_25Cuts : Marks := [([(27, .cols .cell .cell), (29, .cols .cell (.cols .cell .cell)), (33, .cols .cell .cell), (34, .cols .cell (.cols (.cols .cell .cell) .cell)), (35,
  .cols .cell .cell), (39, .cols .cell .cell)], [(5897722, 1148906874, 32)])]

theorem lane9_25Sweep : slices ⟨90, 266, 551, 286, 16, 14, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 8 16 14 1032447 6 512
  14336 11 16384 [(6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7), (6, 8)] [(8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1,
  4), (0, 8)] [] lane9_25Cuts 5 6 = true :=
  by decide +kernel

theorem lane9_25Table : hardAll true 73 (0) [] = true :=
  by decide +kernel

theorem lane9_25Codes0 : codesOn true 73 (0) 0 1 lane9_25Cuts = true :=
  by decide +kernel

theorem lane9_25Codes : codes true 73 (0) lane9_25Cuts = true :=
  codes_all (n := 1) lane9_25Codes0 (by decide +kernel)

def lane9_26Cuts : Marks := [([(25, .cols .cell .cell), (29, .cols (.cols .cell .cell) .cell), (37, .cols .cell .cell)], [])]

theorem lane9_26Sweep : slices ⟨90, 266, 551, 286, 16, 14, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 8 16 14 1032447 6 512
  14336 11 16384 [(6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7), (6, 8)] [(8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1,
  4), (0, 8)] [] lane9_26Cuts 6 7 = true :=
  by decide +kernel

theorem lane9_26Table : hardAll true 73 (0) [] = true :=
  by decide +kernel

theorem lane9_26Codes0 : codesOn true 73 (0) 0 0 lane9_26Cuts = true :=
  by decide +kernel

theorem lane9_26Codes : codes true 73 (0) lane9_26Cuts = true :=
  codes_all (n := 0) lane9_26Codes0 (by decide +kernel)

def lane9_27Cuts : Marks := [([(27, .cols .cell .cell), (33, .cols .cell .cell)], [(7896609, 1150461940, 31), (7994073, 1126015031, 37)])]

theorem lane9_27Sweep : slices ⟨90, 266, 551, 286, 16, 14, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 8 16 14 1032447 6 512
  14336 11 16384 [(6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7), (6, 8)] [(8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1,
  4), (0, 8)] [] lane9_27Cuts 7 8 = true :=
  by decide +kernel

theorem lane9_27Table : hardAll true 73 (0) [] = true :=
  by decide +kernel

theorem lane9_27Codes0 : codesOn true 73 (0) 0 2 lane9_27Cuts = true :=
  by decide +kernel

theorem lane9_27Codes : codes true 73 (0) lane9_27Cuts = true :=
  codes_all (n := 2) lane9_27Codes0 (by decide +kernel)

end AsIf.Trigamma
