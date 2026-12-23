import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from 2^-22 to 2^33, part 26, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def right96_1Cuts : Marks := [([], [(4355476, 791183902, 22)]),
  ([], []),
  ([], [(5268068, 790445943, 30)]),
  ([], []),
  ([], [(6599548, 789530457, 13)]),
  ([], []),
  ([], []),
  ([], [(7947661, 788755576, 26), (8268919, 788589427, 7), (8380419, 788533249, 0)])]

theorem right96_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 96) (unitS 96) (2^23) 19 14 14 [(0, 14)] []
  right96_1Cuts 8 16 = true :=
  by decide +kernel

theorem right96_1Table : hardAll false 96 (0) [] = true :=
  by decide +kernel

theorem right96_1Codes0 : codesOn false 96 (0) 0 6 right96_1Cuts = true :=
  by decide +kernel

theorem right96_1Codes : codes false 96 (0) right96_1Cuts = true :=
  codes_all (n := 6) right96_1Codes0 (by decide +kernel)

end AsIf.Trigamma
