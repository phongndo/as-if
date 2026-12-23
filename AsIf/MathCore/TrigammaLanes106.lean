import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 106, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane14_2Cuts : Marks := [([(2, .cols .cell .cell), (3, .cols (.cols .cell .cell) .cell), (6, .cols .cell .cell), (9, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell), (3, .cols .cell .cell), (4, .cols .cell (.cols .cell (.cols .cell .cell))), (6, .cols .cell (.cols .cell .cell)), (9, .cols
  .cell .cell)], [(5441592, 1118694387, 1), (6250543, 1123289161, 2)])]

theorem lane14_2Sweep : slices ⟨90, 266, 511, 266, 14, 9, 396, byLoss 113⟩ (poles 90 14) (bulk 90 14 10) (slow 90 14 0) 13 3 14 13 1048071 11 16384 1
  6 64 [(11, 0), (11, 1), (11, 2), (11, 3)] [(0, 8), (1, 5), (2, 5), (3, 3), (0, 1)] [6227497] lane14_2Cuts 4 6 = true :=
  by decide +kernel

theorem lane14_2Table : hardAll true 78 (0) [6227497] = true :=
  by decide +kernel

theorem lane14_2Codes0 : codesOn true 78 (0) 0 2 lane14_2Cuts = true :=
  by decide +kernel

theorem lane14_2Codes : codes true 78 (0) lane14_2Cuts = true :=
  codes_all (n := 2) lane14_2Codes0 (by decide +kernel)

def lane14_3Cuts : Marks := [([(4, .cols .cell .cell), (5, .cols .cell .cell)], [(7128616, 1126640508, 3)]),
  ([(4, .cols .cell .cell), (9, .cols .cell .cell), (12, .cols (.rows (.rows (.rows (.rows .cell (.rows .cell (.rows (.rows .cell (.rows (.rows (.rows
  .cell .cell) .cell) .cell)) .cell))) .cell) .cell) .cell) .cell)], [(7446541, 1153584676, 11), (7447053, 1153584676, 11), (7447565, 1153584677, 11),
  (7448077, 1153584677, 11), (7695903, 1133120596, 5)])]

theorem lane14_3Sweep : slices ⟨90, 266, 511, 266, 14, 9, 396, byLoss 113⟩ (poles 90 14) (bulk 90 14 10) (slow 90 14 0) 13 3 14 13 1048071 11 16384 1
  6 64 [(1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (11, 1), (11, 2), (11, 3)] [(0, 8), (1, 5), (2, 5),
  (3, 3), (0, 1)] [] lane14_3Cuts 6 8 = true :=
  by decide +kernel

theorem lane14_3Table : hardAll true 78 (0) [] = true :=
  by decide +kernel

theorem lane14_3Codes0 : codesOn true 78 (0) 0 6 lane14_3Cuts = true :=
  by decide +kernel

theorem lane14_3Codes : codes true 78 (0) lane14_3Cuts = true :=
  codes_all (n := 6) lane14_3Codes0 (by decide +kernel)

def lane14_4Cuts : Marks := [([(4, .cols .cell .cell)], []),
  ([(4, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(450167, 1102150038, 0)]),
  ([], []),
  ([(3, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([], []),
  ([(3, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([(4, .cols .cell (.cols .cell .cell))], []),
  ([(1, .cols (.cols (.cols .cell .cell) .cell) .cell), (4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], [(2320481, 1106980464, 1)]),
  ([(3, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([(3, .cols .cell (.cols .cell .cell)), (4, .cols (.cols .cell .cell) (.cols .cell .cell))], []),
  ([(3, .cols .cell .cell), (4, .cols .cell (.cols .cell .cell))], []),
  ([(3, .cols .cell (.cols .cell .cell))], []),
  ([(4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], [(3691117, 1103977811, 1)]),
  ([(3, .cols .cell (.cols .cell .cell)), (4, .cols .cell .cell)], [(4187204, 1114662414, 3)])]

theorem lane14_4Sweep : slices ⟨90, 153, 283, 152, 16, 9, 283, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 9 0) 8 4 16 8 261647 9 16384 64 6
  128 [(9, 1), (9, 2), (9, 3), (9, 4)] [(4, 4)] [] lane14_4Cuts 0 16 = true :=
  by decide +kernel

theorem lane14_4Table : hardAll true 78 (0) [] = true :=
  by decide +kernel

theorem lane14_4Codes0 : codesOn true 78 (0) 0 4 lane14_4Cuts = true :=
  by decide +kernel

theorem lane14_4Codes : codes true 78 (0) lane14_4Cuts = true :=
  codes_all (n := 4) lane14_4Codes0 (by decide +kernel)

end AsIf.Trigamma
