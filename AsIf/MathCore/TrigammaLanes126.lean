import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 126, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane16_10Cuts : Marks := [([], [(144846, 1093804380, 0)]),
  ([], []),
  ([], []),
  ([], [(1651910, 1092707165, 1)]),
  ([], [(2356673, 1092485686, 1)]),
  ([], []),
  ([], [(3348298, 1093128787, 0), (3640132, 1092579843, 1)]),
  ([], [])]

theorem lane16_10Sweep : slices ⟨90, 198, 373, 197, 13, 7, 328, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 11 0) 10 3 13 10 524167 12 65536 64
  4 80 [(12, 3)] [(3, 2)] [] lane16_10Cuts 0 8 = true :=
  by decide +kernel

theorem lane16_10Table : hardAll true 80 (0) [] = true :=
  by decide +kernel

theorem lane16_10Codes0 : codesOn true 80 (0) 0 5 lane16_10Cuts = true :=
  by decide +kernel

theorem lane16_10Codes : codes true 80 (0) lane16_10Cuts = true :=
  codes_all (n := 5) lane16_10Codes0 (by decide +kernel)

def lane16_11Cuts : Marks := [([], []),
  ([], []),
  ([], [(5635781, 1092636885, 1)]),
  ([], [(6267076, 1092579845, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(8063556, 1092579846, 1)])]

theorem lane16_11Sweep : slices ⟨90, 198, 373, 197, 13, 7, 328, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 11 0) 10 3 13 10 524167 12 65536 64
  4 80 [(12, 3)] [(3, 2)] [6748365, 6768079] lane16_11Cuts 8 16 = true :=
  by decide +kernel

theorem lane16_11Table : hardAll true 80 (0) [6748365, 6768079] = true :=
  by decide +kernel

theorem lane16_11Codes0 : codesOn true 80 (0) 0 3 lane16_11Cuts = true :=
  by decide +kernel

theorem lane16_11Codes : codes true 80 (0) lane16_11Cuts = true :=
  codes_all (n := 3) lane16_11Codes0 (by decide +kernel)

end AsIf.Trigamma
