import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 112, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane14_15Cuts : Marks := [([(1, .cols .cell (.cols .cell .cell))], []),
  ([(4, .cols .cell .cell)], [(4514701, 1102822568, 3)]),
  ([], [(4825015, 1112701176, 0), (4959678, 1115574920, 0)]),
  ([], []),
  ([(2, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell), (4, .cols .cell .cell)], []),
  ([(2, .cols (.cols .cell .cell) .cell), (4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([(1, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([(4, .cols .cell .cell)], []),
  ([], []),
  ([(1, .cols .cell .cell)], []),
  ([], []),
  ([(2, .cols .cell .cell)], []),
  ([], [(8172952, 1105100969, 2)])]

theorem lane14_15Sweep : slices ⟨90, 153, 283, 152, 16, 9, 283, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 9 0) 8 4 16 8 261647 9 16384 384 6
  448 [(9, 0), (9, 1), (9, 2), (9, 3), (9, 4)] [(4, 4)] [] lane14_15Cuts 16 32 = true :=
  by decide +kernel

theorem lane14_15Table : hardAll true 78 (0) [] = true :=
  by decide +kernel

theorem lane14_15Codes0 : codesOn true 78 (0) 0 4 lane14_15Cuts = true :=
  by decide +kernel

theorem lane14_15Codes : codes true 78 (0) lane14_15Cuts = true :=
  codes_all (n := 4) lane14_15Codes0 (by decide +kernel)

def lane14_16Cuts : Marks := [([(16, .cols .cell .cell), (21, .cols (.cols .cell (.cols .cell .cell)) .cell), (22, .cols .cell .cell), (23, .cols (.cols .cell .cell) .cell)],
  [(459729, 1123289157, 20), (967627, 1119968752, 21)]),
  ([(11, .cols .cell .cell), (21, .cols .cell (.cols .cell .cell)), (22, .cols .cell .cell)], [(1695683, 1116973821, 22), (1792471, 1126123251, 20)])]

theorem lane14_16Sweep : slices ⟨90, 266, 511, 266, 14, 9, 396, byLoss 113⟩ (poles 90 14) (bulk 90 14 10) (slow 90 14 0) 13 3 14 13 1048071 11 16384
  448 6 512 [(11, 0), (11, 1), (11, 2), (11, 3)] [(3, 3), (2, 5), (1, 5), (0, 10)] [] lane14_16Cuts 0 2 = true :=
  by decide +kernel

theorem lane14_16Table : hardAll true 78 (0) [] = true :=
  by decide +kernel

theorem lane14_16Codes0 : codesOn true 78 (0) 0 4 lane14_16Cuts = true :=
  by decide +kernel

theorem lane14_16Codes : codes true 78 (0) lane14_16Cuts = true :=
  codes_all (n := 4) lane14_16Codes0 (by decide +kernel)

def lane14_17Cuts : Marks := [([(10, .rows (.rows .cell (.rows .cell (.rows (.rows (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell) .cell) .cell) .cell))) .cell), (13, .cols
  .cell .cell), (16, .cols .cell .cell), (22, .cols .cell .cell)], [(2307024, 1122648125, 20), (2492406, 1159990199, 9), (2492918, 1159990200, 9),
  (2493430, 1159990200, 9)]),
  ([(13, .cols .cell .cell), (21, .cols (.cols .cell .cell) .cell)], [(3748825, 1127198073, 19)])]

theorem lane14_17Sweep : slices ⟨90, 266, 511, 266, 14, 9, 396, byLoss 113⟩ (poles 90 14) (bulk 90 14 10) (slow 90 14 0) 13 3 14 13 1048071 11 16384
  448 6 512 [(2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (11, 1), (11, 2), (11, 3)] [(3, 3), (2, 5), (1, 5), (0,
  10)] [] lane14_17Cuts 2 4 = true :=
  by decide +kernel

theorem lane14_17Table : hardAll true 78 (0) [] = true :=
  by decide +kernel

theorem lane14_17Codes0 : codesOn true 78 (0) 0 5 lane14_17Cuts = true :=
  by decide +kernel

theorem lane14_17Codes : codes true 78 (0) lane14_17Cuts = true :=
  codes_all (n := 5) lane14_17Codes0 (by decide +kernel)

end AsIf.Trigamma
