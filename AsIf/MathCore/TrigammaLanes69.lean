import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 69, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane9_19Cuts : Marks := [([], []),
  ([(3, .cols .cell (.cols .cell .cell))], []),
  ([], [(4781250, 1108320602, 2)]),
  ([(5, .cols .cell .cell)], [(5125049, 1106623066, 3)]),
  ([(3, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([], []),
  ([(1, .cols .cell .cell), (3, .cols .cell (.cols .cell .cell))], []),
  ([], [(6485685, 1112240321, 1)]),
  ([], []),
  ([(3, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([(5, .cols .cell .cell)], [(7287523, 1104884653, 3)]),
  ([(1, .cols .cell .cell), (5, .cols .cell .cell)], []),
  ([], [(7649174, 1114966646, 0)]),
  ([], []),
  ([], [(8140664, 1114553723, 0)])]

theorem lane9_19Sweep : slices ⟨90, 153, 319, 170, 14, 14, 283, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 9 9 14 9 246271 4 512 12288 11
  14336 [(4, 6), (4, 7), (4, 8), (4, 9)] [(9, 3), (8, 2)] [] lane9_19Cuts 16 32 = true :=
  by decide +kernel

theorem lane9_19Table : hardAll true 73 (0) [] = true :=
  by decide +kernel

theorem lane9_19Codes0 : codesOn true 73 (0) 0 6 lane9_19Cuts = true :=
  by decide +kernel

theorem lane9_19Codes : codes true 73 (0) lane9_19Cuts = true :=
  codes_all (n := 6) lane9_19Codes0 (by decide +kernel)

def lane9_20Cuts : Marks := [([(25, .cols .cell .cell), (29, .cols .cell .cell), (33, .cols .cell .cell), (34, .cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols .cell
  .cell)), (37, .cols .cell .cell), (39, .cols .cell .cell)], [(408581, 1132653174, 35), (1048246, 1159349300, 29)])]

theorem lane9_20Sweep : slices ⟨90, 266, 551, 286, 16, 14, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 8 16 14 1032447 6 512
  14336 11 16384 [(6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7), (6, 8)] [(8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1,
  4), (0, 8)] [] lane9_20Cuts 0 1 = true :=
  by decide +kernel

theorem lane9_20Table : hardAll true 73 (0) [] = true :=
  by decide +kernel

theorem lane9_20Codes0 : codesOn true 73 (0) 0 2 lane9_20Cuts = true :=
  by decide +kernel

theorem lane9_20Codes : codes true 73 (0) lane9_20Cuts = true :=
  codes_all (n := 2) lane9_20Codes0 (by decide +kernel)

def lane9_21Cuts : Marks := [([(26, .cols .cell .cell), (29, .cols (.cols .cell .cell) .cell), (31, .cols .cell .cell), (33, .cols .cell (.cols .cell .cell)), (34, .cols .cell
  (.cols (.cols .cell .cell) .cell)), (38, .cols .cell (.cols .cell .cell)), (39, .cols .cell .cell)], [])]

theorem lane9_21Sweep : slices ⟨90, 266, 551, 286, 16, 14, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 8 16 14 1032447 6 512
  14336 11 16384 [(6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7), (6, 8)] [(8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1,
  4), (0, 8)] [] lane9_21Cuts 1 2 = true :=
  by decide +kernel

theorem lane9_21Table : hardAll true 73 (0) [] = true :=
  by decide +kernel

theorem lane9_21Codes0 : codesOn true 73 (0) 0 0 lane9_21Cuts = true :=
  by decide +kernel

theorem lane9_21Codes : codes true 73 (0) lane9_21Cuts = true :=
  codes_all (n := 0) lane9_21Codes0 (by decide +kernel)

end AsIf.Trigamma
