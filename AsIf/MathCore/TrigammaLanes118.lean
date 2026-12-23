import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 118, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane15_10Cuts : Marks := [([], [(114058, 1092636863, 1), (173459, 1093063105, 0)]),
  ([], [(1047429, 1092518495, 1)]),
  ([], [(1303711, 1094134520, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3593880, 1093431750, 0)]),
  ([], [(3920263, 1092556187, 1)])]

theorem lane15_10Sweep : slices ⟨90, 198, 373, 197, 13, 8, 328, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 11 0) 10 4 13 10 524047 11 32768
  128 5 160 [(11, 4)] [(4, 2)] [] lane15_10Cuts 0 8 = true :=
  by decide +kernel

theorem lane15_10Table : hardAll true 79 (0) [] = true :=
  by decide +kernel

theorem lane15_10Codes0 : codesOn true 79 (0) 0 6 lane15_10Cuts = true :=
  by decide +kernel

theorem lane15_10Codes : codes true 79 (0) lane15_10Cuts = true :=
  codes_all (n := 6) lane15_10Codes0 (by decide +kernel)

def lane15_11Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(6517145, 1093518087, 0), (6642310, 1092535755, 1)]),
  ([], []),
  ([], []),
  ([], [(8224392, 1092579837, 1)])]

theorem lane15_11Sweep : slices ⟨90, 198, 373, 197, 13, 8, 328, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 11 0) 10 4 13 10 524047 11 32768
  128 5 160 [(11, 4)] [(4, 2)] [] lane15_11Cuts 8 16 = true :=
  by decide +kernel

theorem lane15_11Table : hardAll true 79 (0) [] = true :=
  by decide +kernel

theorem lane15_11Codes0 : codesOn true 79 (0) 0 3 lane15_11Cuts = true :=
  by decide +kernel

theorem lane15_11Codes : codes true 79 (0) lane15_11Cuts = true :=
  codes_all (n := 3) lane15_11Codes0 (by decide +kernel)

end AsIf.Trigamma
