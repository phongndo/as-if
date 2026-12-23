import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 136, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane17_14Cuts : Marks := [([(4, .rows .cell (.rows .cell (.rows (.rows .cell (.rows (.rows .cell (.rows .cell (.rows (.rows .cell (.rows (.rows (.rows .cell .cell) .cell)
  .cell)) .cell))) .cell)) .cell)))], [(439228, 1132570718, 3), (439292, 1132570718, 3), (439356, 1132570719, 3), (439420, 1132570719, 3), (439484,
  1132570719, 3)]),
  ([], []),
  ([], [(1454137, 1118694390, 6), (1454201, 1118694391, 6)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane17_14Sweep : slices ⟨90, 198, 335, 178, 9, 6, 328, byLoss 113⟩ (poles 90 7) (bulk 90 14 10) (slow 90 11 0) 9 0 7 9 524224 13 131072 56 3
  64 [(1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (13, 0)] [(0, 8)] [] lane17_14Cuts 0 8 = true :=
  by decide +kernel

theorem lane17_14Table : hardAll true 81 (0) [] = true :=
  by decide +kernel

theorem lane17_14Codes0 : codesOn true 81 (0) 0 7 lane17_14Cuts = true :=
  by decide +kernel

theorem lane17_14Codes : codes true 81 (0) lane17_14Cuts = true :=
  codes_all (n := 7) lane17_14Codes0 (by decide +kernel)

def lane17_15Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane17_15Sweep : slices ⟨90, 198, 335, 178, 9, 6, 328, byLoss 113⟩ (poles 90 7) (bulk 90 14 10) (slow 90 11 0) 9 0 7 9 524224 13 131072 56 3
  64 [(13, 0)] [(0, 8)] [] lane17_15Cuts 8 16 = true :=
  by decide +kernel

theorem lane17_15Table : hardAll true 81 (0) [] = true :=
  by decide +kernel

theorem lane17_15Codes0 : codesOn true 81 (0) 0 0 lane17_15Cuts = true :=
  by decide +kernel

theorem lane17_15Codes : codes true 81 (0) lane17_15Cuts = true :=
  codes_all (n := 0) lane17_15Codes0 (by decide +kernel)

def lane18_0Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane18_0Sweep : slices ⟨90, 198, 335, 178, 9, 5, 328, byLoss 113⟩ (poles 90 7) (bulk 90 14 10) (slow 90 11 0) 9 0 7 9 524256 14 262144 1 2 4
  [(14, 0)] [(0, 3)] [] lane18_0Cuts 0 8 = true :=
  by decide +kernel

theorem lane18_0Table : hardAll true 82 (0) [] = true :=
  by decide +kernel

theorem lane18_0Codes0 : codesOn true 82 (0) 0 0 lane18_0Cuts = true :=
  by decide +kernel

theorem lane18_0Codes : codes true 82 (0) lane18_0Cuts = true :=
  codes_all (n := 0) lane18_0Codes0 (by decide +kernel)

def lane18_1Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(1, .rows (.rows (.rows .cell (.rows (.rows .cell (.rows (.rows .cell (.rows .cell (.rows (.rows (.rows .cell (.rows (.rows .cell .cell) (.rows
  .cell .cell))) (.rows (.rows (.rows .cell .cell) (.rows .cell .cell)) (.rows (.rows .cell .cell) (.rows .cell .cell)))) (.rows (.rows (.rows (.rows
  .cell .cell) (.rows .cell .cell)) .cell) .cell)))) .cell)) .cell)) .cell) .cell)], [(6904099, 1122648131, 0), (6904131, 1122648131, 0), (6904163,
  1122648131, 0), (6904195, 1122648131, 0), (6904227, 1122648131, 0), (6904259, 1122648131, 0), (6904291, 1122648131, 0), (6904323, 1122648131, 0),
  (6904355, 1122648131, 0), (6904387, 1122648131, 0), (6904419, 1122648131, 0), (6904451, 1122648131, 0), (6904483, 1122648131, 0), (6904515,
  1122648131, 0), (6904547, 1122648131, 0), (6904579, 1122648132, 0), (6904611, 1122648132, 0), (6904643, 1122648132, 0), (6904675, 1122648132, 0),
  (6904707, 1122648132, 0), (6904739, 1122648132, 0), (6904771, 1122648132, 0), (6904803, 1122648132, 0), (6904835, 1122648132, 0), (6904867,
  1122648132, 0), (6904899, 1122648132, 0), (6904931, 1122648132, 0), (6904963, 1122648132, 0), (6904995, 1122648132, 0), (6905027, 1122648132, 0)]),
  ([], []),
  ([], [])]

theorem lane18_1Sweep : slices ⟨90, 198, 335, 178, 9, 5, 328, byLoss 113⟩ (poles 90 7) (bulk 90 14 10) (slow 90 11 0) 9 0 7 9 524256 14 262144 1 2 4
  [(1, 0), (3, 0), (4, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (13, 0), (14, 0)] [(0, 3)] [] lane18_1Cuts 8 16 = true :=
  by decide +kernel

theorem lane18_1Table : hardAll true 82 (0) [] = true :=
  by decide +kernel

theorem lane18_1Codes0 : codesOn true 82 (0) 0 30 lane18_1Cuts = true :=
  by decide +kernel

theorem lane18_1Codes : codes true 82 (0) lane18_1Cuts = true :=
  codes_all (n := 30) lane18_1Codes0 (by decide +kernel)

end AsIf.Trigamma
