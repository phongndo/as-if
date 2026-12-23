import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 145, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane20_5Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane20_5Sweep : slices ⟨90, 153, 247, 134, 7, 3, 283, byLoss 113⟩ (poles 90 7) (bulk 90 38 10) (slow 90 9 0) 7 0 7 7 262136 15 1048576 1 3 8
  [(15, 0)] [(0, 7)] [] lane20_5Cuts 20 24 = true :=
  by decide +kernel

theorem lane20_5Table : hardAll true 84 (0) [] = true :=
  by decide +kernel

theorem lane20_5Codes0 : codesOn true 84 (0) 0 0 lane20_5Cuts = true :=
  by decide +kernel

theorem lane20_5Codes : codes true 84 (0) lane20_5Cuts = true :=
  codes_all (n := 0) lane20_5Codes0 (by decide +kernel)

def lane20_6Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane20_6Sweep : slices ⟨90, 153, 247, 134, 7, 3, 283, byLoss 113⟩ (poles 90 7) (bulk 90 38 10) (slow 90 9 0) 7 0 7 7 262136 15 1048576 1 3 8
  [(15, 0)] [(0, 7)] [] lane20_6Cuts 24 28 = true :=
  by decide +kernel

theorem lane20_6Table : hardAll true 84 (0) [] = true :=
  by decide +kernel

theorem lane20_6Codes0 : codesOn true 84 (0) 0 0 lane20_6Cuts = true :=
  by decide +kernel

theorem lane20_6Codes : codes true 84 (0) lane20_6Cuts = true :=
  codes_all (n := 0) lane20_6Codes0 (by decide +kernel)

def lane20_7Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane20_7Sweep : slices ⟨90, 153, 247, 134, 7, 3, 283, byLoss 113⟩ (poles 90 7) (bulk 90 38 10) (slow 90 9 0) 7 0 7 7 262136 15 1048576 1 3 8
  [(15, 0)] [(0, 7)] [] lane20_7Cuts 28 32 = true :=
  by decide +kernel

theorem lane20_7Table : hardAll true 84 (0) [] = true :=
  by decide +kernel

theorem lane20_7Codes0 : codesOn true 84 (0) 0 0 lane20_7Cuts = true :=
  by decide +kernel

theorem lane20_7Codes : codes true 84 (0) lane20_7Cuts = true :=
  codes_all (n := 0) lane20_7Codes0 (by decide +kernel)

def lane21_0Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane21_0Sweep : slices ⟨90, 153, 247, 134, 7, 2, 283, byLoss 113⟩ (poles 90 7) (bulk 90 41 10) (slow 90 9 0) 7 0 7 7 262140 16 2097152 1 2 4
  [(16, 0)] [(0, 3)] [] lane21_0Cuts 0 4 = true :=
  by decide +kernel

theorem lane21_0Table : hardAll true 85 (0) [] = true :=
  by decide +kernel

theorem lane21_0Codes0 : codesOn true 85 (0) 0 0 lane21_0Cuts = true :=
  by decide +kernel

theorem lane21_0Codes : codes true 85 (0) lane21_0Cuts = true :=
  codes_all (n := 0) lane21_0Codes0 (by decide +kernel)

end AsIf.Trigamma
