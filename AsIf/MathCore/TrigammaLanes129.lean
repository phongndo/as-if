import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 129, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane16_17Cuts : Marks := [([], []),
  ([], [(3546096, 1116129704, 15)])]

theorem lane16_17Sweep : slices ⟨90, 266, 471, 246, 12, 7, 396, byLoss 113⟩ (poles 90 7) (bulk 90 14 10) (slow 90 14 0) 12 0 7 12 1048448 13 65536 112
  4 128 [(13, 0)] [(0, 16)] [] lane16_17Cuts 2 4 = true :=
  by decide +kernel

theorem lane16_17Table : hardAll true 80 (0) [] = true :=
  by decide +kernel

theorem lane16_17Codes0 : codesOn true 80 (0) 0 1 lane16_17Cuts = true :=
  by decide +kernel

theorem lane16_17Codes : codes true 80 (0) lane16_17Cuts = true :=
  codes_all (n := 1) lane16_17Codes0 (by decide +kernel)

def lane16_18Cuts : Marks := [([], [(4590449, 1117283782, 14), (4647031, 1129158660, 8), (4647159, 1129158661, 8), (4777588, 1122648131, 11)]),
  ([], [])]

theorem lane16_18Sweep : slices ⟨90, 266, 471, 246, 12, 7, 396, byLoss 113⟩ (poles 90 7) (bulk 90 14 10) (slow 90 14 0) 12 0 7 12 1048448 13 65536 112
  4 128 [(13, 0)] [(0, 16)] [] lane16_18Cuts 4 6 = true :=
  by decide +kernel

theorem lane16_18Table : hardAll true 80 (0) [] = true :=
  by decide +kernel

theorem lane16_18Codes0 : codesOn true 80 (0) 0 4 lane16_18Cuts = true :=
  by decide +kernel

theorem lane16_18Codes : codes true 80 (0) lane16_18Cuts = true :=
  codes_all (n := 4) lane16_18Codes0 (by decide +kernel)

def lane16_19Cuts : Marks := [([], []),
  ([], [])]

theorem lane16_19Sweep : slices ⟨90, 266, 471, 246, 12, 7, 396, byLoss 113⟩ (poles 90 7) (bulk 90 14 10) (slow 90 14 0) 12 0 7 12 1048448 13 65536 112
  4 128 [(13, 0)] [(0, 16)] [] lane16_19Cuts 6 8 = true :=
  by decide +kernel

theorem lane16_19Table : hardAll true 80 (0) [] = true :=
  by decide +kernel

theorem lane16_19Codes0 : codesOn true 80 (0) 0 0 lane16_19Cuts = true :=
  by decide +kernel

theorem lane16_19Codes : codes true 80 (0) lane16_19Cuts = true :=
  codes_all (n := 0) lane16_19Codes0 (by decide +kernel)

def lane17_0Cuts : Marks := [([(4, .rows .cell (.rows .cell (.rows (.rows .cell (.rows (.rows .cell (.rows .cell (.rows (.rows .cell (.rows (.rows (.rows .cell .cell) .cell)
  .cell)) .cell))) .cell)) .cell)))], [(439172, 1132570718, 3), (439236, 1132570718, 3), (439300, 1132570718, 3), (439364, 1132570719, 3), (439428,
  1132570719, 3), (439492, 1132570719, 3)]),
  ([], []),
  ([], [(1454151, 1118694390, 0), (1454215, 1118694391, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane17_0Sweep : slices ⟨90, 198, 335, 178, 9, 6, 328, byLoss 113⟩ (poles 90 7) (bulk 90 14 10) (slow 90 11 0) 9 0 7 9 524224 13 131072 1 3 8
  [(1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (13, 0)] [(0, 7)] [] lane17_0Cuts 0 8 = true :=
  by decide +kernel

theorem lane17_0Table : hardAll true 81 (0) [] = true :=
  by decide +kernel

theorem lane17_0Codes0 : codesOn true 81 (0) 0 8 lane17_0Cuts = true :=
  by decide +kernel

theorem lane17_0Codes : codes true 81 (0) lane17_0Cuts = true :=
  codes_all (n := 8) lane17_0Codes0 (by decide +kernel)

end AsIf.Trigamma
