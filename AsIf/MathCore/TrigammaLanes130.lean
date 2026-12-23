import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 130, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane17_1Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane17_1Sweep : slices ⟨90, 198, 335, 178, 9, 6, 328, byLoss 113⟩ (poles 90 7) (bulk 90 14 10) (slow 90 11 0) 9 0 7 9 524224 13 131072 1 3 8
  [(13, 0)] [(0, 7)] [] lane17_1Cuts 8 16 = true :=
  by decide +kernel

theorem lane17_1Table : hardAll true 81 (0) [] = true :=
  by decide +kernel

theorem lane17_1Codes0 : codesOn true 81 (0) 0 0 lane17_1Cuts = true :=
  by decide +kernel

theorem lane17_1Codes : codes true 81 (0) lane17_1Cuts = true :=
  codes_all (n := 0) lane17_1Codes0 (by decide +kernel)

def lane17_2Cuts : Marks := [([], []),
  ([(4, .cols .cell .cell)], [(530636, 1107283580, 1)]),
  ([], []),
  ([(2, .cols .cell .cell)], [(2070669, 1105100982, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([(2, .cols .cell .cell), (4, .cols .cell .cell)], [(3759884, 1107283581, 1), (4051081, 1113060874, 3), (4051145, 1113060875, 3)])]

theorem lane17_2Sweep : slices ⟨90, 198, 335, 178, 16, 6, 328, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 11 0) 9 1 16 9 524225 13 131072 8 3
  16 [(13, 0), (13, 1)] [(1, 4)] [] lane17_2Cuts 0 8 = true :=
  by decide +kernel

theorem lane17_2Table : hardAll true 81 (0) [] = true :=
  by decide +kernel

theorem lane17_2Codes0 : codesOn true 81 (0) 0 5 lane17_2Cuts = true :=
  by decide +kernel

theorem lane17_2Codes : codes true 81 (0) lane17_2Cuts = true :=
  codes_all (n := 5) lane17_2Codes0 (by decide +kernel)

end AsIf.Trigamma
