import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 142, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane19_3Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane19_3Sweep : slices ⟨90, 153, 247, 134, 7, 4, 283, byLoss 113⟩ (poles 90 7) (bulk 90 36 10) (slow 90 9 0) 7 0 7 7 262128 14 524288 1 4 16
  [(14, 0)] [(0, 15)] [] lane19_3Cuts 12 16 = true :=
  by decide +kernel

theorem lane19_3Table : hardAll true 83 (0) [] = true :=
  by decide +kernel

theorem lane19_3Codes0 : codesOn true 83 (0) 0 0 lane19_3Cuts = true :=
  by decide +kernel

theorem lane19_3Codes : codes true 83 (0) lane19_3Cuts = true :=
  codes_all (n := 0) lane19_3Codes0 (by decide +kernel)

def lane19_4Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane19_4Sweep : slices ⟨90, 153, 247, 134, 7, 4, 283, byLoss 113⟩ (poles 90 7) (bulk 90 36 10) (slow 90 9 0) 7 0 7 7 262128 14 524288 1 4 16
  [(14, 0)] [(0, 15)] [] lane19_4Cuts 16 20 = true :=
  by decide +kernel

theorem lane19_4Table : hardAll true 83 (0) [] = true :=
  by decide +kernel

theorem lane19_4Codes0 : codesOn true 83 (0) 0 0 lane19_4Cuts = true :=
  by decide +kernel

theorem lane19_4Codes : codes true 83 (0) lane19_4Cuts = true :=
  codes_all (n := 0) lane19_4Codes0 (by decide +kernel)

def lane19_5Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane19_5Sweep : slices ⟨90, 153, 247, 134, 7, 4, 283, byLoss 113⟩ (poles 90 7) (bulk 90 36 10) (slow 90 9 0) 7 0 7 7 262128 14 524288 1 4 16
  [(14, 0)] [(0, 15)] [] lane19_5Cuts 20 24 = true :=
  by decide +kernel

theorem lane19_5Table : hardAll true 83 (0) [] = true :=
  by decide +kernel

theorem lane19_5Codes0 : codesOn true 83 (0) 0 0 lane19_5Cuts = true :=
  by decide +kernel

theorem lane19_5Codes : codes true 83 (0) lane19_5Cuts = true :=
  codes_all (n := 0) lane19_5Codes0 (by decide +kernel)

end AsIf.Trigamma
