import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 143, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane19_6Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane19_6Sweep : slices ⟨90, 153, 247, 134, 7, 4, 283, byLoss 113⟩ (poles 90 7) (bulk 90 36 10) (slow 90 9 0) 7 0 7 7 262128 14 524288 1 4 16
  [(14, 0)] [(0, 15)] [] lane19_6Cuts 24 28 = true :=
  by decide +kernel

theorem lane19_6Table : hardAll true 83 (0) [] = true :=
  by decide +kernel

theorem lane19_6Codes0 : codesOn true 83 (0) 0 0 lane19_6Cuts = true :=
  by decide +kernel

theorem lane19_6Codes : codes true 83 (0) lane19_6Cuts = true :=
  codes_all (n := 0) lane19_6Codes0 (by decide +kernel)

def lane19_7Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane19_7Sweep : slices ⟨90, 153, 247, 134, 7, 4, 283, byLoss 113⟩ (poles 90 7) (bulk 90 36 10) (slow 90 9 0) 7 0 7 7 262128 14 524288 1 4 16
  [(14, 0)] [(0, 15)] [] lane19_7Cuts 28 32 = true :=
  by decide +kernel

theorem lane19_7Table : hardAll true 83 (0) [] = true :=
  by decide +kernel

theorem lane19_7Codes0 : codesOn true 83 (0) 0 0 lane19_7Cuts = true :=
  by decide +kernel

theorem lane19_7Codes : codes true 83 (0) lane19_7Cuts = true :=
  codes_all (n := 0) lane19_7Codes0 (by decide +kernel)

def lane20_0Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane20_0Sweep : slices ⟨90, 153, 247, 134, 7, 3, 283, byLoss 113⟩ (poles 90 7) (bulk 90 38 10) (slow 90 9 0) 7 0 7 7 262136 15 1048576 1 3 8
  [(15, 0)] [(0, 7)] [] lane20_0Cuts 0 4 = true :=
  by decide +kernel

theorem lane20_0Table : hardAll true 84 (0) [] = true :=
  by decide +kernel

theorem lane20_0Codes0 : codesOn true 84 (0) 0 0 lane20_0Cuts = true :=
  by decide +kernel

theorem lane20_0Codes : codes true 84 (0) lane20_0Cuts = true :=
  codes_all (n := 0) lane20_0Codes0 (by decide +kernel)

end AsIf.Trigamma
