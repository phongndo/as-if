import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 139, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane18_9Cuts : Marks := [([], []),
  ([], []),
  ([], [(5580339, 1093431770, 0)]),
  ([], []),
  ([], []),
  ([], [(7159985, 1092579851, 1), (7160017, 1092579852, 1)]),
  ([], []),
  ([], [])]

theorem lane18_9Sweep : slices ⟨90, 198, 335, 178, 13, 5, 328, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 11 0) 9 1 13 9 524257 14 262144 16 2
  20 [(14, 1)] [(1, 2)] [5580307] lane18_9Cuts 8 16 = true :=
  by decide +kernel

theorem lane18_9Table : hardAll true 82 (0) [5580307] = true :=
  by decide +kernel

theorem lane18_9Codes0 : codesOn true 82 (0) 0 3 lane18_9Cuts = true :=
  by decide +kernel

theorem lane18_9Codes : codes true 82 (0) lane18_9Cuts = true :=
  codes_all (n := 3) lane18_9Codes0 (by decide +kernel)

def lane18_10Cuts : Marks := [([], []),
  ([], [(704948, 1094255071, 3)]),
  ([], []),
  ([], []),
  ([], [(2580501, 1095436200, 2)]),
  ([], []),
  ([], []),
  ([], [(3743991, 1099178661, 0), (3877302, 1097099915, 1), (4085588, 1094255073, 3)])]

theorem lane18_10Sweep : slices ⟨90, 198, 335, 178, 9, 5, 328, byLoss 113⟩ (poles 90 7) (bulk 90 13 10) (slow 90 11 0) 9 0 7 9 524256 14 262144 20 2
  24 [(14, 0)] [(0, 4)] [] lane18_10Cuts 0 8 = true :=
  by decide +kernel

theorem lane18_10Table : hardAll true 82 (0) [] = true :=
  by decide +kernel

theorem lane18_10Codes0 : codesOn true 82 (0) 0 5 lane18_10Cuts = true :=
  by decide +kernel

theorem lane18_10Codes : codes true 82 (0) lane18_10Cuts = true :=
  codes_all (n := 5) lane18_10Codes0 (by decide +kernel)

def lane18_11Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(3, .rows (.rows (.rows (.rows .cell (.rows (.rows .cell (.rows (.rows .cell (.rows (.rows .cell (.rows (.rows (.rows .cell .cell) .cell) .cell))
  .cell)) .cell)) .cell)) .cell) .cell) .cell)], [(7907893, 1095436200, 2), (7907925, 1095436200, 2), (7907957, 1095436201, 2)])]

theorem lane18_11Sweep : slices ⟨90, 198, 335, 178, 9, 5, 328, byLoss 113⟩ (poles 90 7) (bulk 90 13 10) (slow 90 11 0) 9 0 7 9 524256 14 262144 20 2
  24 [(1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (13, 0), (14, 0)] [(0, 4)] [] lane18_11Cuts 8
  16 = true :=
  by decide +kernel

theorem lane18_11Table : hardAll true 82 (0) [] = true :=
  by decide +kernel

theorem lane18_11Codes0 : codesOn true 82 (0) 0 3 lane18_11Cuts = true :=
  by decide +kernel

theorem lane18_11Codes : codes true 82 (0) lane18_11Cuts = true :=
  codes_all (n := 3) lane18_11Codes0 (by decide +kernel)

end AsIf.Trigamma
