import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 135, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane17_12Cuts : Marks := [([(2, .cols .cell .cell)], [(431088, 1100868067, 3)]),
  ([], [(530612, 1107283579, 1), (965681, 1101992680, 3)]),
  ([(2, .cols .cell .cell)], [(1536370, 1103376417, 2)]),
  ([(2, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([(2, .cols .cell .cell)], []),
  ([], [(3759860, 1107283580, 1), (4051127, 1113060875, 0)])]

theorem lane17_12Sweep : slices ⟨90, 198, 335, 178, 16, 6, 328, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 11 0) 9 1 16 9 524225 13 131072 48
  3 56 [(13, 0), (13, 1)] [(1, 4)] [] lane17_12Cuts 0 8 = true :=
  by decide +kernel

theorem lane17_12Table : hardAll true 81 (0) [] = true :=
  by decide +kernel

theorem lane17_12Codes0 : codesOn true 81 (0) 0 6 lane17_12Cuts = true :=
  by decide +kernel

theorem lane17_12Codes : codes true 81 (0) lane17_12Cuts = true :=
  codes_all (n := 6) lane17_12Codes0 (by decide +kernel)

def lane17_13Cuts : Marks := [([], []),
  ([], []),
  ([], [(5701237, 1108696680, 1), (5701301, 1108696681, 1), (5705138, 1103376418, 2)]),
  ([], []),
  ([(2, .cols .cell .cell)], [(6807475, 1105100983, 2)]),
  ([(1, .cols .cell .cell)], [(6921334, 1110550690, 0), (6921398, 1110550691, 0)]),
  ([], []),
  ([], [])]

theorem lane17_13Sweep : slices ⟨90, 198, 335, 178, 16, 6, 328, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 11 0) 9 1 16 9 524225 13 131072 48
  3 56 [(13, 0), (13, 1)] [(1, 4)] [] lane17_13Cuts 8 16 = true :=
  by decide +kernel

theorem lane17_13Table : hardAll true 81 (0) [] = true :=
  by decide +kernel

theorem lane17_13Codes0 : codesOn true 81 (0) 0 6 lane17_13Cuts = true :=
  by decide +kernel

theorem lane17_13Codes : codes true 81 (0) lane17_13Cuts = true :=
  codes_all (n := 6) lane17_13Codes0 (by decide +kernel)

end AsIf.Trigamma
