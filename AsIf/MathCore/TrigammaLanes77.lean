import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 77, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane10_19Cuts : Marks := [([(3, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([(1, .cols .cell (.cols .cell .cell)), (3, .cols (.cols .cell (.cols .cell .cell)) .cell)], [(4635341, 1109747100, 2)]),
  ([], []),
  ([(5, .cols .cell .cell)], []),
  ([], []),
  ([(3, .cols .cell (.cols .cell .cell)), (4, .cols .cell .cell), (5, .cols .cell .cell)], [(5724531, 1104906955, 3)]),
  ([], []),
  ([(5, .cols .cell .cell)], []),
  ([(1, .cols .cell .cell)], []),
  ([(5, .cols .cell .cell)], []),
  ([], [(6822527, 1108684028, 2)]),
  ([(3, .cols .cell (.cols .cell .cell)), (5, .cols .cell .cell)], []),
  ([], []),
  ([], [(7862715, 1106041000, 3)]),
  ([], []),
  ([(3, .cols .cell (.cols .cell .cell))], [])]

theorem lane10_19Sweep : slices ⟨90, 153, 319, 170, 14, 13, 283, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 9 8 14 9 254207 5 1024 6144
  10 7168 [(5, 5), (5, 6), (5, 7), (5, 8)] [(8, 3), (7, 2)] [] lane10_19Cuts 16 32 = true :=
  by decide +kernel

theorem lane10_19Table : hardAll true 74 (0) [] = true :=
  by decide +kernel

theorem lane10_19Codes0 : codesOn true 74 (0) 0 4 lane10_19Cuts = true :=
  by decide +kernel

theorem lane10_19Codes : codes true 74 (0) lane10_19Cuts = true :=
  codes_all (n := 4) lane10_19Codes0 (by decide +kernel)

def lane10_20Cuts : Marks := [([(17, .cols .cell .cell), (21, .cols .cell .cell), (23, .cols .cell .cell), (29, .cols (.cols .cell .cell) .cell), (31, .cols .cell .cell), (33,
  .cols .cell .cell), (34, .cols (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell))) .cell), (35, .cols .cell .cell)], [])]

theorem lane10_20Sweep : slices ⟨90, 266, 551, 286, 16, 13, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 7 16 14 1040511 7 1024
  7168 10 8192 [(7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6), (7, 7)] [(7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)]
  [703991] lane10_20Cuts 0 1 = true :=
  by decide +kernel

theorem lane10_20Table : hardAll true 74 (0) [703991] = true :=
  by decide +kernel

theorem lane10_20Codes0 : codesOn true 74 (0) 0 0 lane10_20Cuts = true :=
  by decide +kernel

theorem lane10_20Codes : codes true 74 (0) lane10_20Cuts = true :=
  codes_all (n := 0) lane10_20Codes0 (by decide +kernel)

def lane10_21Cuts : Marks := [([(12, .cols .cell .cell), (27, .cols .cell .cell), (29, .cols .cell .cell), (32, .cols .cell (.cols .cell .cell)), (33, .cols .cell .cell), (35,
  .cols .cell .cell)], [(1268961, 1121513893, 34), (1392451, 1156267930, 25)])]

theorem lane10_21Sweep : slices ⟨90, 266, 551, 286, 16, 13, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 7 16 14 1040511 7 1024
  7168 10 8192 [(7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6), (7, 7)] [(7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] []
  lane10_21Cuts 1 2 = true :=
  by decide +kernel

theorem lane10_21Table : hardAll true 74 (0) [] = true :=
  by decide +kernel

theorem lane10_21Codes0 : codesOn true 74 (0) 0 2 lane10_21Cuts = true :=
  by decide +kernel

theorem lane10_21Codes : codes true 74 (0) lane10_21Cuts = true :=
  codes_all (n := 2) lane10_21Codes0 (by decide +kernel)

end AsIf.Trigamma
