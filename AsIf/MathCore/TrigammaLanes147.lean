import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 147, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane21_6Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane21_6Sweep : slices ⟨90, 153, 247, 134, 7, 2, 283, byLoss 113⟩ (poles 90 7) (bulk 90 41 10) (slow 90 9 0) 7 0 7 7 262140 16 2097152 1 2 4
  [(16, 0)] [(0, 3)] [] lane21_6Cuts 24 28 = true :=
  by decide +kernel

theorem lane21_6Table : hardAll true 85 (0) [] = true :=
  by decide +kernel

theorem lane21_6Codes0 : codesOn true 85 (0) 0 0 lane21_6Cuts = true :=
  by decide +kernel

theorem lane21_6Codes : codes true 85 (0) lane21_6Cuts = true :=
  codes_all (n := 0) lane21_6Codes0 (by decide +kernel)

def lane21_7Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane21_7Sweep : slices ⟨90, 153, 247, 134, 7, 2, 283, byLoss 113⟩ (poles 90 7) (bulk 90 41 10) (slow 90 9 0) 7 0 7 7 262140 16 2097152 1 2 4
  [(16, 0)] [(0, 3)] [] lane21_7Cuts 28 32 = true :=
  by decide +kernel

theorem lane21_7Table : hardAll true 85 (0) [] = true :=
  by decide +kernel

theorem lane21_7Codes0 : codesOn true 85 (0) 0 0 lane21_7Cuts = true :=
  by decide +kernel

theorem lane21_7Codes : codes true 85 (0) lane21_7Cuts = true :=
  codes_all (n := 0) lane21_7Codes0 (by decide +kernel)

def lane22_0Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane22_0Sweep : slices ⟨90, 128, 201, 111, 7, 1, 258, byLoss 113⟩ (poles 90 7) (bulk 90 24 10) (slow 90 8 0) 6 0 7 6 131070 16 4194304 1 0 2
  [(16, 0)] [(0, 1)] [] lane22_0Cuts 0 16 = true :=
  by decide +kernel

theorem lane22_0Table : hardAll true 86 (0) [] = true :=
  by decide +kernel

theorem lane22_0Codes0 : codesOn true 86 (0) 0 0 lane22_0Cuts = true :=
  by decide +kernel

theorem lane22_0Codes : codes true 86 (0) lane22_0Cuts = true :=
  codes_all (n := 0) lane22_0Codes0 (by decide +kernel)

def lane22_1Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane22_1Sweep : slices ⟨90, 128, 201, 111, 7, 1, 258, byLoss 113⟩ (poles 90 7) (bulk 90 24 10) (slow 90 8 0) 6 0 7 6 131070 16 4194304 1 0 2
  [(16, 0)] [(0, 1)] [] lane22_1Cuts 16 32 = true :=
  by decide +kernel

theorem lane22_1Table : hardAll true 86 (0) [] = true :=
  by decide +kernel

theorem lane22_1Codes0 : codesOn true 86 (0) 0 0 lane22_1Cuts = true :=
  by decide +kernel

theorem lane22_1Codes : codes true 86 (0) lane22_1Cuts = true :=
  codes_all (n := 0) lane22_1Codes0 (by decide +kernel)

def lane22_2Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane22_2Sweep : slices ⟨90, 128, 201, 111, 7, 1, 258, byLoss 113⟩ (poles 90 7) (bulk 90 24 10) (slow 90 8 0) 6 0 7 6 131070 16 4194304 1 0 2
  [(16, 0)] [(0, 1)] [] lane22_2Cuts 32 48 = true :=
  by decide +kernel

theorem lane22_2Table : hardAll true 86 (0) [] = true :=
  by decide +kernel

theorem lane22_2Codes0 : codesOn true 86 (0) 0 0 lane22_2Cuts = true :=
  by decide +kernel

theorem lane22_2Codes : codes true 86 (0) lane22_2Cuts = true :=
  codes_all (n := 0) lane22_2Codes0 (by decide +kernel)

end AsIf.Trigamma
