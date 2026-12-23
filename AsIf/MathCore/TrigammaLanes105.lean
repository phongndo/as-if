import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 105, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane13_19Cuts : Marks := [([(14, .cols .cell .cell)], [(6333417, 1157115727, 13), (6363037, 1121758482, 22), (6604712, 1124777543, 21), (7234444, 1117952556, 23)]),
  ([(11, .cols .cell (.rows .cell (.rows (.rows (.rows .cell (.rows (.rows .cell (.rows .cell (.rows (.rows .cell .cell) .cell))) .cell)) .cell)
  .cell))), (15, .cols .cell .cell), (19, .cols .cell .cell), (23, .cols .cell .cell)], [(7954419, 1170341647, 10), (7955443, 1170341647, 10),
  (7956467, 1170341648, 10), (7957491, 1170341648, 10), (8268757, 1141807606, 17)])]

theorem lane13_19Sweep : slices ⟨90, 266, 511, 266, 16, 10, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 13 4 16 13 1047567 10 8192
  896 7 1024 [(1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (10, 1), (10, 2), (10, 3), (10, 4)] [(4, 4), (3, 4),
  (2, 4), (1, 4), (0, 8)] [] lane13_19Cuts 6 8 = true :=
  by decide +kernel

theorem lane13_19Table : hardAll true 77 (0) [] = true :=
  by decide +kernel

theorem lane13_19Codes0 : codesOn true 77 (0) 0 9 lane13_19Cuts = true :=
  by decide +kernel

theorem lane13_19Codes : codes true 77 (0) lane13_19Cuts = true :=
  codes_all (n := 9) lane13_19Codes0 (by decide +kernel)

def lane14_0Cuts : Marks := [([(6, .cols .cell .cell), (8, .cols (.cols .cell .cell) .cell), (9, .cols .cell .cell)], [(836656, 1122648124, 2)]),
  ([(2, .cols .cell .cell), (6, .cols .cell (.cols .cell .cell)), (9, .cols .cell .cell), (13, .cols .cell .cell)], [(1088569, 1118313697, 1)])]

theorem lane14_0Sweep : slices ⟨90, 266, 511, 266, 14, 9, 396, byLoss 113⟩ (poles 90 14) (bulk 90 14 10) (slow 90 14 0) 13 3 14 13 1048071 11 16384 1
  6 64 [(11, 0), (11, 1), (11, 2), (11, 3)] [(0, 8), (1, 5), (2, 5), (3, 3), (0, 1)] [] lane14_0Cuts 0 2 = true :=
  by decide +kernel

theorem lane14_0Table : hardAll true 78 (0) [] = true :=
  by decide +kernel

theorem lane14_0Codes0 : codesOn true 78 (0) 0 2 lane14_0Cuts = true :=
  by decide +kernel

theorem lane14_0Codes : codes true 78 (0) lane14_0Cuts = true :=
  codes_all (n := 2) lane14_0Codes0 (by decide +kernel)

def lane14_1Cuts : Marks := [([(2, .cols .cell (.cols .cell .cell)), (8, .cols (.cols .cell .cell) .cell), (9, .cols .cell .cell), (10, .cols .cell .cell), (11, .cols .cell
  .cell), (14, .cols .cell (.rows (.rows .cell (.rows .cell (.rows (.rows (.rows (.rows (.rows (.rows .cell (.rows .cell .cell)) .cell) .cell) .cell)
  .cell) .cell))) .cell))], [(2314289, 1122045964, 2), (2491914, 1159990199, 13), (2492426, 1159990199, 13), (2493450, 1159990200, 13)]),
  ([(4, .cols .cell .cell), (9, .cols .cell .cell), (11, .cols .cell .cell)], [(3161143, 1119096054, 1), (3479101, 1116973822, 1), (3631147, 1125194940,
  3), (4003860, 1143253561, 8), (4172837, 1128451918, 4)])]

theorem lane14_1Sweep : slices ⟨90, 266, 511, 266, 14, 9, 396, byLoss 113⟩ (poles 90 14) (bulk 90 14 10) (slow 90 14 0) 13 3 14 13 1048071 11 16384 1
  6 64 [(1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (11, 1), (11, 2), (11, 3)] [(0, 8), (1, 5), (2, 5),
  (3, 3), (0, 1)] [2492938] lane14_1Cuts 2 4 = true :=
  by decide +kernel

theorem lane14_1Table : hardAll true 78 (0) [2492938] = true :=
  by decide +kernel

theorem lane14_1Codes0 : codesOn true 78 (0) 0 9 lane14_1Cuts = true :=
  by decide +kernel

theorem lane14_1Codes : codes true 78 (0) lane14_1Cuts = true :=
  codes_all (n := 9) lane14_1Codes0 (by decide +kernel)

end AsIf.Trigamma
