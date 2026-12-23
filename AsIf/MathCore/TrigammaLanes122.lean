import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 122, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane16_0Cuts : Marks := [([], [(669070, 1118694390, 1)]),
  ([], [(1704461, 1120443391, 2)])]

theorem lane16_0Sweep : slices ⟨90, 266, 471, 246, 12, 7, 396, byLoss 113⟩ (poles 90 7) (bulk 90 14 10) (slow 90 14 0) 12 0 7 12 1048448 13 65536 1 4
  16 [(13, 0)] [(0, 15)] [] lane16_0Cuts 0 2 = true :=
  by decide +kernel

theorem lane16_0Table : hardAll true 80 (0) [] = true :=
  by decide +kernel

theorem lane16_0Codes0 : codesOn true 80 (0) 0 2 lane16_0Cuts = true :=
  by decide +kernel

theorem lane16_0Codes : codes true 80 (0) lane16_0Cuts = true :=
  codes_all (n := 2) lane16_0Codes0 (by decide +kernel)

def lane16_1Cuts : Marks := [([], []),
  ([], [])]

theorem lane16_1Sweep : slices ⟨90, 266, 471, 246, 12, 7, 396, byLoss 113⟩ (poles 90 7) (bulk 90 14 10) (slow 90 14 0) 12 0 7 12 1048448 13 65536 1 4
  16 [(13, 0)] [(0, 15)] [] lane16_1Cuts 2 4 = true :=
  by decide +kernel

theorem lane16_1Table : hardAll true 80 (0) [] = true :=
  by decide +kernel

theorem lane16_1Codes0 : codesOn true 80 (0) 0 0 lane16_1Cuts = true :=
  by decide +kernel

theorem lane16_1Codes : codes true 80 (0) lane16_1Cuts = true :=
  codes_all (n := 0) lane16_1Codes0 (by decide +kernel)

def lane16_2Cuts : Marks := [([(7, .rows (.rows .cell (.rows .cell (.rows (.rows .cell (.rows .cell (.rows .cell (.rows (.rows .cell (.rows (.rows (.rows .cell .cell) .cell)
  .cell)) .cell)))) .cell))) .cell)], [(4646921, 1129158660, 6), (4647049, 1129158660, 6), (4647177, 1129158661, 6), (4777484, 1122648130, 3),
  (4777612, 1122648131, 3)]),
  ([], [])]

theorem lane16_2Sweep : slices ⟨90, 266, 471, 246, 12, 7, 396, byLoss 113⟩ (poles 90 7) (bulk 90 14 10) (slow 90 14 0) 12 0 7 12 1048448 13 65536 1 4
  16 [(1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (13, 0)] [(0, 15)] [] lane16_2Cuts 4 6 = true :=
  by decide +kernel

theorem lane16_2Table : hardAll true 80 (0) [] = true :=
  by decide +kernel

theorem lane16_2Codes0 : codesOn true 80 (0) 0 5 lane16_2Cuts = true :=
  by decide +kernel

theorem lane16_2Codes : codes true 80 (0) lane16_2Cuts = true :=
  codes_all (n := 5) lane16_2Codes0 (by decide +kernel)

def lane16_3Cuts : Marks := [([], []),
  ([], [])]

theorem lane16_3Sweep : slices ⟨90, 266, 471, 246, 12, 7, 396, byLoss 113⟩ (poles 90 7) (bulk 90 14 10) (slow 90 14 0) 12 0 7 12 1048448 13 65536 1 4
  16 [(13, 0)] [(0, 15)] [] lane16_3Cuts 6 8 = true :=
  by decide +kernel

theorem lane16_3Table : hardAll true 80 (0) [] = true :=
  by decide +kernel

theorem lane16_3Codes0 : codesOn true 80 (0) 0 0 lane16_3Cuts = true :=
  by decide +kernel

theorem lane16_3Codes : codes true 80 (0) lane16_3Cuts = true :=
  codes_all (n := 0) lane16_3Codes0 (by decide +kernel)

end AsIf.Trigamma
