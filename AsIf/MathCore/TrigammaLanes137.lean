import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 137, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane18_2Cuts : Marks := [([], []),
  ([], []),
  ([], [(1132934, 1107283581, 1), (1132966, 1107283582, 1)]),
  ([(4, .rows .cell (.rows (.rows .cell (.rows .cell (.rows (.rows .cell (.rows .cell (.rows .cell (.rows .cell (.rows (.rows (.rows (.rows .cell .cell)
  (.rows .cell .cell)) .cell) .cell))))) .cell))) .cell))], [(1948708, 1116129705, 3), (1948740, 1116129705, 3), (1948772, 1116129705, 3), (1948804,
  1116129705, 3), (1948836, 1116129706, 3), (1948868, 1116129706, 3), (1948900, 1116129706, 3), (1948932, 1116129706, 3)]),
  ([], []),
  ([], []),
  ([], []),
  ([(1, .rows (.rows (.rows .cell (.rows (.rows .cell (.rows .cell (.rows (.rows (.rows .cell (.rows .cell (.rows (.rows .cell .cell) .cell))) .cell)
  .cell))) .cell)) .cell) .cell)], [(3761735, 1103376419, 0), (3761767, 1103376419, 0), (3761799, 1103376420, 0)])]

theorem lane18_2Sweep : slices ⟨90, 198, 335, 178, 9, 5, 328, byLoss 113⟩ (poles 90 7) (bulk 90 13 10) (slow 90 11 0) 9 0 7 9 524256 14 262144 4 2 8
  [(1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (13, 0), (14, 0)] [(0, 4)] [] lane18_2Cuts 0 8 =
  true :=
  by decide +kernel

theorem lane18_2Table : hardAll true 82 (0) [] = true :=
  by decide +kernel

theorem lane18_2Codes0 : codesOn true 82 (0) 0 13 lane18_2Cuts = true :=
  by decide +kernel

theorem lane18_2Codes : codes true 82 (0) lane18_2Cuts = true :=
  codes_all (n := 13) lane18_2Codes0 (by decide +kernel)

def lane18_3Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane18_3Sweep : slices ⟨90, 198, 335, 178, 9, 5, 328, byLoss 113⟩ (poles 90 7) (bulk 90 13 10) (slow 90 11 0) 9 0 7 9 524256 14 262144 4 2 8
  [(14, 0)] [(0, 4)] [] lane18_3Cuts 8 16 = true :=
  by decide +kernel

theorem lane18_3Table : hardAll true 82 (0) [] = true :=
  by decide +kernel

theorem lane18_3Codes0 : codesOn true 82 (0) 0 0 lane18_3Cuts = true :=
  by decide +kernel

theorem lane18_3Codes : codes true 82 (0) lane18_3Cuts = true :=
  codes_all (n := 0) lane18_3Codes0 (by decide +kernel)

def lane18_4Cuts : Marks := [([], []),
  ([], [(593770, 1097099915, 1), (908936, 1100868069, 3)]),
  ([], []),
  ([], []),
  ([], [(2580491, 1095436199, 0)]),
  ([], []),
  ([], []),
  ([], [(3743977, 1099178660, 2), (3744009, 1099178661, 2), (3877290, 1097099915, 1), (3877322, 1097099916, 1)])]

theorem lane18_4Sweep : slices ⟨90, 198, 335, 178, 9, 5, 328, byLoss 113⟩ (poles 90 7) (bulk 90 13 10) (slow 90 11 0) 9 0 7 9 524256 14 262144 8 2 12
  [(14, 0)] [(0, 4)] [] lane18_4Cuts 0 8 = true :=
  by decide +kernel

theorem lane18_4Table : hardAll true 82 (0) [] = true :=
  by decide +kernel

theorem lane18_4Codes0 : codesOn true 82 (0) 0 7 lane18_4Cuts = true :=
  by decide +kernel

theorem lane18_4Codes : codes true 82 (0) lane18_4Cuts = true :=
  codes_all (n := 7) lane18_4Codes0 (by decide +kernel)

def lane18_5Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7907915, 1095436200, 0), (7907947, 1095436201, 0)])]

theorem lane18_5Sweep : slices ⟨90, 198, 335, 178, 9, 5, 328, byLoss 113⟩ (poles 90 7) (bulk 90 13 10) (slow 90 11 0) 9 0 7 9 524256 14 262144 8 2 12
  [(14, 0)] [(0, 4)] [] lane18_5Cuts 8 16 = true :=
  by decide +kernel

theorem lane18_5Table : hardAll true 82 (0) [] = true :=
  by decide +kernel

theorem lane18_5Codes0 : codesOn true 82 (0) 0 2 lane18_5Cuts = true :=
  by decide +kernel

theorem lane18_5Codes : codes true 82 (0) lane18_5Cuts = true :=
  codes_all (n := 2) lane18_5Codes0 (by decide +kernel)

end AsIf.Trigamma
