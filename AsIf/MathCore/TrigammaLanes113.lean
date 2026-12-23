import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 113, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane14_18Cuts : Marks := [([(17, .cols .cell .cell)], [(4815845, 1135965043, 16), (5147589, 1117609655, 22)]),
  ([(16, .cols .cell (.cols .cell .cell)), (23, .cols .cell .cell)], [(6025178, 1127800247, 19)])]

theorem lane14_18Sweep : slices ⟨90, 266, 511, 266, 14, 9, 396, byLoss 113⟩ (poles 90 14) (bulk 90 14 10) (slow 90 14 0) 13 3 14 13 1048071 11 16384
  448 6 512 [(11, 0), (11, 1), (11, 2), (11, 3)] [(3, 3), (2, 5), (1, 5), (0, 10)] [] lane14_18Cuts 4 6 = true :=
  by decide +kernel

theorem lane14_18Table : hardAll true 78 (0) [] = true :=
  by decide +kernel

theorem lane14_18Codes0 : codesOn true 78 (0) 0 3 lane14_18Cuts = true :=
  by decide +kernel

theorem lane14_18Codes : codes true 78 (0) lane14_18Cuts = true :=
  codes_all (n := 3) lane14_18Codes0 (by decide +kernel)

def lane14_19Cuts : Marks := [([(21, .cols .cell (.cols .cell .cell)), (22, .cols .cell .cell), (23, .cols .cell .cell)], [(7311824, 1122648127, 20)]),
  ([(12, .cols .cell (.rows (.rows (.rows (.rows .cell (.rows .cell (.rows (.rows .cell (.rows (.rows (.rows .cell .cell) .cell) .cell)) .cell))) .cell)
  .cell) .cell)), (16, .cols .cell (.cols .cell .cell)), (17, .cols .cell .cell), (21, .cols .cell (.cols .cell .cell)), (22, .cols .cell .cell), (23,
  .cols .cell .cell)], [(7446515, 1153584676, 11), (7447027, 1153584676, 11), (7447539, 1153584677, 11), (7448051, 1153584677, 11), (7695841,
  1133120595, 17)])]

theorem lane14_19Sweep : slices ⟨90, 266, 511, 266, 14, 9, 396, byLoss 113⟩ (poles 90 14) (bulk 90 14 10) (slow 90 14 0) 13 2 14 13 1048071 11 16384
  448 6 512 [(1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (11, 1), (11, 2)] [(3, 3), (2, 5), (1, 5), (0,
  10)] [] lane14_19Cuts 6 8 = true :=
  by decide +kernel

theorem lane14_19Table : hardAll true 78 (0) [] = true :=
  by decide +kernel

theorem lane14_19Codes0 : codesOn true 78 (0) 0 6 lane14_19Cuts = true :=
  by decide +kernel

theorem lane14_19Codes : codes true 78 (0) lane14_19Cuts = true :=
  codes_all (n := 6) lane14_19Codes0 (by decide +kernel)

def lane15_0Cuts : Marks := [([(3, .cols (.cols .cell .cell) .cell), (4, .cols .cell .cell), (12, .rows (.rows .cell (.rows .cell (.rows .cell (.rows (.rows .cell (.rows (.rows
  (.rows .cell (.rows (.rows .cell .cell) .cell)) .cell) .cell)) .cell)))) .cell)], [(295948, 1139094823, 7), (476934, 1155790748, 11), (477190,
  1155790748, 11), (477446, 1155790749, 11), (477702, 1155790749, 11), (477958, 1155790749, 11)]),
  ([(4, .cols .cell .cell)], [(1802014, 1117283779, 1), (1819410, 1129158659, 4)])]

theorem lane15_0Sweep : slices ⟨90, 266, 511, 266, 14, 8, 396, byLoss 113⟩ (poles 90 14) (bulk 90 14 10) (slow 90 14 0) 13 2 14 13 1048323 12 32768 1
  5 32 [(1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (12, 1), (12, 2)] [(0, 8), (1, 5), (2, 3),
  (0, 1)] [] lane15_0Cuts 0 2 = true :=
  by decide +kernel

theorem lane15_0Table : hardAll true 79 (0) [] = true :=
  by decide +kernel

theorem lane15_0Codes0 : codesOn true 79 (0) 0 8 lane15_0Cuts = true :=
  by decide +kernel

theorem lane15_0Codes : codes true 79 (0) lane15_0Cuts = true :=
  codes_all (n := 8) lane15_0Codes0 (by decide +kernel)

end AsIf.Trigamma
