import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 148, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane22_3Cuts : Marks := [([], []),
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

theorem lane22_3Sweep : slices ⟨90, 128, 201, 111, 7, 1, 258, byLoss 113⟩ (poles 90 7) (bulk 90 24 10) (slow 90 8 0) 6 0 7 6 131070 16 4194304 1 0 2
  [(16, 0)] [(0, 1)] [] lane22_3Cuts 48 64 = true :=
  by decide +kernel

theorem lane22_3Table : hardAll true 86 (0) [] = true :=
  by decide +kernel

theorem lane22_3Codes0 : codesOn true 86 (0) 0 0 lane22_3Cuts = true :=
  by decide +kernel

theorem lane22_3Codes : codes true 86 (0) lane22_3Cuts = true :=
  codes_all (n := 0) lane22_3Codes0 (by decide +kernel)

end AsIf.Trigamma
