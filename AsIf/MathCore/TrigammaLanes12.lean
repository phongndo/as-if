import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 12, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane2_3Cuts : Marks := [([(2, .cols .cell .cell), (3, .cols (.cols .cell .cell) .cell), (4, .cols .cell (.cols .cell (.cols .cell .cell))), (5, .cols .cell (.cols .cell
  .cell)), (8, .cols .cell (.cols (.cols .cell .cell) .cell)), (9, .cols .cell .cell), (10, .cols .cell .cell), (11, .cols (.cols .cell .cell) .cell),
  (13, .cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell) .cell), (14, .cols .cell .cell), (16, .cols (.cols .cell .cell) .cell),
  (17, .cols .cell .cell), (19, .cols .cell .cell), (25, .cols .cell .cell), (27, .cols (.cols .cell .cell) .cell)], [(6311824, 1176875574, 16),
  (6416563, 1133385309, 5), (6479787, 1123969895, 3), (6540332, 1117029414, 1)])]

theorem lane2_3Sweep : slices ⟨90, 320, 481, 251, 16, 21, 450, byLoss 142⟩ (poles 90 16) (bulk 90 14 10) (slow 90 16 6) 6 14 16 6 32767 0 4 1 18
  262144 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(0, 6), (1,
  4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (12, 4), (13, 4), (14, 4), (15, 4), (0, 1)] [] lane2_3Cuts 3 4
  = true :=
  by decide +kernel

theorem lane2_3Table : hardAll true 66 (0) [] = true :=
  by decide +kernel

theorem lane2_3Codes0 : codesOn true 66 (0) 0 4 lane2_3Cuts = true :=
  by decide +kernel

theorem lane2_3Codes : codes true 66 (0) lane2_3Cuts = true :=
  codes_all (n := 4) lane2_3Codes0 (by decide +kernel)

def lane2_4Cuts : Marks := [([(4, .cols .cell .cell), (9, .cols .cell .cell)], [(508759, 1101262726, 0)]),
  ([(4, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols .cell .cell)], [(2384915, 1113679613, 8), (2483782, 1107497900, 4), (2539900, 1104078305,
  2), (2582412, 1102143638, 1), (2607816, 1101217294, 0)])]

theorem lane2_4Sweep : slices ⟨90, 320, 331, 176, 11, 21, 450, byLoss 142⟩ (poles 90 11) (bulk 90 13 10) (slow 90 16 6) 6 15 11 6 32767 0 4 262144 18
  524288 [(0, 13), (0, 14), (0, 15)] [(14, 3), (15, 6), (14, 1)] [] lane2_4Cuts 0 2 = true :=
  by decide +kernel

theorem lane2_4Table : hardAll true 66 (0) [] = true :=
  by decide +kernel

theorem lane2_4Codes0 : codesOn true 66 (0) 0 6 lane2_4Cuts = true :=
  by decide +kernel

theorem lane2_4Codes : codes true 66 (0) lane2_4Cuts = true :=
  codes_all (n := 6) lane2_4Codes0 (by decide +kernel)

def lane2_5Cuts : Marks := [([(9, .cols .cell .cell), (10, .cols (.cols .cell .cell) .cell)], [(4592315, 1106851483, 4), (4602272, 1106156687, 4), (4609602, 1105677279, 3),
  (4635820, 1104156654, 3)]),
  ([(4, .cols .cell .cell), (8, .cols .cell .cell), (10, .cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell))], [(6570490, 1114574395, 8)])]

theorem lane2_5Sweep : slices ⟨90, 320, 331, 176, 11, 21, 450, byLoss 142⟩ (poles 90 11) (bulk 90 13 10) (slow 90 16 6) 6 15 11 6 32767 0 4 262144 18
  524288 [(0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (0, 15)] [(14, 3), (15, 6), (14, 1)] [] lane2_5Cuts 2 4 = true :=
  by decide +kernel

theorem lane2_5Table : hardAll true 66 (0) [] = true :=
  by decide +kernel

theorem lane2_5Codes0 : codesOn true 66 (0) 0 5 lane2_5Cuts = true :=
  by decide +kernel

theorem lane2_5Codes : codes true 66 (0) lane2_5Cuts = true :=
  codes_all (n := 5) lane2_5Codes0 (by decide +kernel)

end AsIf.Trigamma
