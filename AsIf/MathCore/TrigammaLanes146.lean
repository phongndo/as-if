import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 146, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane21_1Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane21_1Sweep : slices ⟨90, 153, 247, 134, 7, 2, 283, byLoss 113⟩ (poles 90 7) (bulk 90 41 10) (slow 90 9 0) 7 0 7 7 262140 16 2097152 1 2 4
  [(16, 0)] [(0, 3)] [] lane21_1Cuts 4 8 = true :=
  by decide +kernel

theorem lane21_1Table : hardAll true 85 (0) [] = true :=
  by decide +kernel

theorem lane21_1Codes0 : codesOn true 85 (0) 0 0 lane21_1Cuts = true :=
  by decide +kernel

theorem lane21_1Codes : codes true 85 (0) lane21_1Cuts = true :=
  codes_all (n := 0) lane21_1Codes0 (by decide +kernel)

def lane21_2Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane21_2Sweep : slices ⟨90, 153, 247, 134, 7, 2, 283, byLoss 113⟩ (poles 90 7) (bulk 90 41 10) (slow 90 9 0) 7 0 7 7 262140 16 2097152 1 2 4
  [(16, 0)] [(0, 3)] [] lane21_2Cuts 8 12 = true :=
  by decide +kernel

theorem lane21_2Table : hardAll true 85 (0) [] = true :=
  by decide +kernel

theorem lane21_2Codes0 : codesOn true 85 (0) 0 0 lane21_2Cuts = true :=
  by decide +kernel

theorem lane21_2Codes : codes true 85 (0) lane21_2Cuts = true :=
  codes_all (n := 0) lane21_2Codes0 (by decide +kernel)

def lane21_3Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane21_3Sweep : slices ⟨90, 153, 247, 134, 7, 2, 283, byLoss 113⟩ (poles 90 7) (bulk 90 41 10) (slow 90 9 0) 7 0 7 7 262140 16 2097152 1 2 4
  [(16, 0)] [(0, 3)] [] lane21_3Cuts 12 16 = true :=
  by decide +kernel

theorem lane21_3Table : hardAll true 85 (0) [] = true :=
  by decide +kernel

theorem lane21_3Codes0 : codesOn true 85 (0) 0 0 lane21_3Cuts = true :=
  by decide +kernel

theorem lane21_3Codes : codes true 85 (0) lane21_3Cuts = true :=
  codes_all (n := 0) lane21_3Codes0 (by decide +kernel)

def lane21_4Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane21_4Sweep : slices ⟨90, 153, 247, 134, 7, 2, 283, byLoss 113⟩ (poles 90 7) (bulk 90 41 10) (slow 90 9 0) 7 0 7 7 262140 16 2097152 1 2 4
  [(16, 0)] [(0, 3)] [] lane21_4Cuts 16 20 = true :=
  by decide +kernel

theorem lane21_4Table : hardAll true 85 (0) [] = true :=
  by decide +kernel

theorem lane21_4Codes0 : codesOn true 85 (0) 0 0 lane21_4Cuts = true :=
  by decide +kernel

theorem lane21_4Codes : codes true 85 (0) lane21_4Cuts = true :=
  codes_all (n := 0) lane21_4Codes0 (by decide +kernel)

def lane21_5Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane21_5Sweep : slices ⟨90, 153, 247, 134, 7, 2, 283, byLoss 113⟩ (poles 90 7) (bulk 90 41 10) (slow 90 9 0) 7 0 7 7 262140 16 2097152 1 2 4
  [(16, 0)] [(0, 3)] [] lane21_5Cuts 20 24 = true :=
  by decide +kernel

theorem lane21_5Table : hardAll true 85 (0) [] = true :=
  by decide +kernel

theorem lane21_5Codes0 : codesOn true 85 (0) 0 0 lane21_5Cuts = true :=
  by decide +kernel

theorem lane21_5Codes : codes true 85 (0) lane21_5Cuts = true :=
  codes_all (n := 0) lane21_5Codes0 (by decide +kernel)

end AsIf.Trigamma
