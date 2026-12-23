import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 50, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane7_12Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(2060691, 1092804143, 0)]),
  ([], [(2192158, 1092736026, 0)]),
  ([], [(2386470, 1093254481, 1), (2451823, 1093309236, 1)]),
  ([], []),
  ([], [(2977932, 1092854721, 0)]),
  ([], [(3240785, 1092728404, 0)]),
  ([], [(3635829, 1092521796, 0)]),
  ([], []),
  ([], [(4090115, 1093343356, 1)])]

theorem lane7_12Sweep : slices ⟨90, 153, 319, 170, 13, 16, 283, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 9 0) 9 12 13 9 200703 2 128 24576
  13 32768 [(2, 12)] [(12, 2)] [] lane7_12Cuts 0 16 = true :=
  by decide +kernel

theorem lane7_12Table : hardAll true 71 (0) [] = true :=
  by decide +kernel

theorem lane7_12Codes0 : codesOn true 71 (0) 0 8 lane7_12Cuts = true :=
  by decide +kernel

theorem lane7_12Codes : codes true 71 (0) lane7_12Cuts = true :=
  codes_all (n := 8) lane7_12Codes0 (by decide +kernel)

def lane7_13Cuts : Marks := [([(2, .cols .cell .cell)], [(4218951, 1094215665, 1), (4351998, 1093427050, 1), (4417893, 1093313255, 1)]),
  ([], [(4553048, 1092543526, 0)]),
  ([], []),
  ([(2, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7371743, 1092501727, 0)]),
  ([], [(7695028, 1093215568, 1)]),
  ([], []),
  ([], [])]

theorem lane7_13Sweep : slices ⟨90, 153, 319, 170, 13, 16, 283, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 9 0) 9 12 13 9 200703 2 128 24576
  13 32768 [(2, 11), (2, 12)] [(12, 2)] [] lane7_13Cuts 16 32 = true :=
  by decide +kernel

theorem lane7_13Table : hardAll true 71 (0) [] = true :=
  by decide +kernel

theorem lane7_13Codes0 : codesOn true 71 (0) 0 6 lane7_13Cuts = true :=
  by decide +kernel

theorem lane7_13Codes : codes true 71 (0) lane7_13Cuts = true :=
  codes_all (n := 6) lane7_13Codes0 (by decide +kernel)

def lane7_14Cuts : Marks := [([], [(164130, 1092473459, 1)]),
  ([], []),
  ([], [(626296, 1092805123, 1)]),
  ([], []),
  ([], []),
  ([], [(1351418, 1094124756, 0)]),
  ([], [(1676870, 1093286070, 0)]),
  ([], []),
  ([], []),
  ([], [(2527588, 1092959234, 0)]),
  ([], []),
  ([], []),
  ([], [(3382933, 1094079945, 0)]),
  ([], []),
  ([], []),
  ([], [])]

theorem lane7_14Sweep : slices ⟨90, 153, 319, 170, 13, 16, 283, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 9 0) 9 12 13 9 200703 2 128 32768
  13 40960 [(2, 12)] [(12, 2)] [] lane7_14Cuts 0 16 = true :=
  by decide +kernel

theorem lane7_14Table : hardAll true 71 (0) [] = true :=
  by decide +kernel

theorem lane7_14Codes0 : codesOn true 71 (0) 0 6 lane7_14Cuts = true :=
  by decide +kernel

theorem lane7_14Codes : codes true 71 (0) lane7_14Cuts = true :=
  codes_all (n := 6) lane7_14Codes0 (by decide +kernel)

end AsIf.Trigamma
