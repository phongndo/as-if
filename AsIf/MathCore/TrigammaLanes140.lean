import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 140, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane18_12Cuts : Marks := [([], []),
  ([], [(908920, 1100868068, 3)]),
  ([], [(1132954, 1107283581, 1), (1132986, 1107283582, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(3, .rows (.rows (.rows .cell (.rows (.rows .cell (.rows .cell (.rows (.rows (.rows .cell (.rows .cell (.rows (.rows .cell .cell) .cell))) .cell)
  .cell))) .cell)) .cell) .cell)], [(3761753, 1103376419, 2), (3761785, 1103376420, 2), (3761817, 1103376420, 2)])]

theorem lane18_12Sweep : slices ⟨90, 198, 335, 178, 9, 5, 328, byLoss 113⟩ (poles 90 7) (bulk 90 13 10) (slow 90 11 0) 9 0 7 9 524256 14 262144 24 2
  28 [(2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (13, 0), (14, 0)] [(0, 4)] [] lane18_12Cuts 0 8 =
  true :=
  by decide +kernel

theorem lane18_12Table : hardAll true 82 (0) [] = true :=
  by decide +kernel

theorem lane18_12Codes0 : codesOn true 82 (0) 0 6 lane18_12Cuts = true :=
  by decide +kernel

theorem lane18_12Codes : codes true 82 (0) lane18_12Cuts = true :=
  codes_all (n := 6) lane18_12Codes0 (by decide +kernel)

def lane18_13Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane18_13Sweep : slices ⟨90, 198, 335, 178, 9, 5, 328, byLoss 113⟩ (poles 90 7) (bulk 90 13 10) (slow 90 11 0) 9 0 7 9 524256 14 262144 24 2
  28 [(14, 0)] [(0, 4)] [] lane18_13Cuts 8 16 = true :=
  by decide +kernel

theorem lane18_13Table : hardAll true 82 (0) [] = true :=
  by decide +kernel

theorem lane18_13Codes0 : codesOn true 82 (0) 0 0 lane18_13Cuts = true :=
  by decide +kernel

theorem lane18_13Codes : codes true 82 (0) lane18_13Cuts = true :=
  codes_all (n := 0) lane18_13Codes0 (by decide +kernel)

def lane18_14Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([(4, .rows .cell (.rows (.rows .cell (.rows .cell (.rows (.rows .cell (.rows .cell (.rows .cell (.rows .cell (.rows (.rows (.rows (.rows .cell .cell)
  (.rows .cell .cell)) .cell) .cell))))) .cell))) .cell))], [(1948732, 1116129705, 3), (1948764, 1116129705, 3), (1948796, 1116129705, 3), (1948860,
  1116129706, 3), (1948892, 1116129706, 3), (1948924, 1116129706, 3), (1948956, 1116129706, 3)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane18_14Sweep : slices ⟨90, 198, 335, 178, 9, 5, 328, byLoss 113⟩ (poles 90 7) (bulk 90 14 10) (slow 90 11 0) 9 0 7 9 524256 14 262144 28 2
  32 [(1, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (13, 0), (14, 0)] [(0, 4)] [1948828] lane18_14Cuts 0
  8 = true :=
  by decide +kernel

theorem lane18_14Table : hardAll true 82 (0) [1948828] = true :=
  by decide +kernel

theorem lane18_14Codes0 : codesOn true 82 (0) 0 7 lane18_14Cuts = true :=
  by decide +kernel

theorem lane18_14Codes : codes true 82 (0) lane18_14Cuts = true :=
  codes_all (n := 7) lane18_14Codes0 (by decide +kernel)

def lane18_15Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(3, .rows (.rows (.rows .cell (.rows (.rows .cell (.rows (.rows .cell (.rows .cell (.rows (.rows (.rows .cell (.rows (.rows .cell .cell) (.rows
  .cell .cell))) (.rows (.rows (.rows .cell .cell) (.rows .cell .cell)) (.rows (.rows .cell .cell) (.rows .cell .cell)))) (.rows (.rows (.rows (.rows
  .cell .cell) .cell) .cell) .cell)))) .cell)) .cell)) .cell) .cell)], [(6904093, 1122648131, 2), (6904125, 1122648131, 2), (6904157, 1122648131, 2),
  (6904189, 1122648131, 2), (6904221, 1122648131, 2), (6904253, 1122648131, 2), (6904285, 1122648131, 2), (6904317, 1122648131, 2), (6904349,
  1122648131, 2), (6904381, 1122648131, 2), (6904413, 1122648131, 2), (6904445, 1122648131, 2), (6904477, 1122648131, 2), (6904509, 1122648131, 2),
  (6904541, 1122648131, 2), (6904573, 1122648132, 2), (6904605, 1122648132, 2), (6904637, 1122648132, 2), (6904669, 1122648132, 2), (6904701,
  1122648132, 2), (6904733, 1122648132, 2), (6904765, 1122648132, 2), (6904797, 1122648132, 2), (6904829, 1122648132, 2), (6904861, 1122648132, 2),
  (6904893, 1122648132, 2), (6904925, 1122648132, 2), (6904957, 1122648132, 2), (6904989, 1122648132, 2), (6905021, 1122648132, 2)]),
  ([], []),
  ([], [])]

theorem lane18_15Sweep : slices ⟨90, 198, 335, 178, 9, 5, 328, byLoss 113⟩ (poles 90 7) (bulk 90 14 10) (slow 90 11 0) 9 0 7 9 524256 14 262144 28 2
  32 [(1, 0), (2, 0), (3, 0), (4, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (13, 0), (14, 0)] [(0, 4)] [] lane18_15Cuts 8 16 =
  true :=
  by decide +kernel

theorem lane18_15Table : hardAll true 82 (0) [] = true :=
  by decide +kernel

theorem lane18_15Codes0 : codesOn true 82 (0) 0 30 lane18_15Cuts = true :=
  by decide +kernel

theorem lane18_15Codes : codes true 82 (0) lane18_15Cuts = true :=
  codes_all (n := 30) lane18_15Codes0 (by decide +kernel)

end AsIf.Trigamma
