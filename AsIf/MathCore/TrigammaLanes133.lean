import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 133, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane17_7Cuts : Marks := [([], [(4621918, 1092579848, 0)]),
  ([], []),
  ([], []),
  ([], [(5804377, 1093804391, 1)]),
  ([], []),
  ([], []),
  ([], [(7750942, 1092579850, 0)]),
  ([], [])]

theorem lane17_7Sweep : slices ⟨90, 198, 335, 178, 13, 6, 328, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 11 0) 9 2 13 9 524227 13 131072 24 3
  32 [(13, 2)] [(2, 2)] [] lane17_7Cuts 8 16 = true :=
  by decide +kernel

theorem lane17_7Table : hardAll true 81 (0) [] = true :=
  by decide +kernel

theorem lane17_7Codes0 : codesOn true 81 (0) 0 3 lane17_7Cuts = true :=
  by decide +kernel

theorem lane17_7Codes : codes true 81 (0) lane17_7Cuts = true :=
  codes_all (n := 3) lane17_7Codes0 (by decide +kernel)

def lane17_8Cuts : Marks := [([], [(294887, 1093804389, 0)]),
  ([], [(720099, 1092707171, 1)]),
  ([(2, .cols .cell .cell)], []),
  ([], [(2039333, 1093128792, 0)]),
  ([], []),
  ([], []),
  ([], [(3326695, 1093804391, 0)]),
  ([], [(4034150, 1093431766, 0)])]

theorem lane17_8Sweep : slices ⟨90, 198, 335, 178, 13, 6, 328, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 11 0) 9 2 13 9 524227 13 131072 32 3
  40 [(13, 1), (13, 2)] [(2, 2)] [] lane17_8Cuts 0 8 = true :=
  by decide +kernel

theorem lane17_8Table : hardAll true 81 (0) [] = true :=
  by decide +kernel

theorem lane17_8Codes0 : codesOn true 81 (0) 0 5 lane17_8Cuts = true :=
  by decide +kernel

theorem lane17_8Codes : codes true 81 (0) lane17_8Cuts = true :=
  codes_all (n := 5) lane17_8Codes0 (by decide +kernel)

def lane17_9Cuts : Marks := [([], [(4621922, 1092579849, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(6741413, 1093128794, 0)]),
  ([], [(6856166, 1093431767, 0)]),
  ([], [(7750946, 1092579850, 1)]),
  ([], [])]

theorem lane17_9Sweep : slices ⟨90, 198, 335, 178, 13, 6, 328, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 11 0) 9 2 13 9 524227 13 131072 32 3
  40 [(13, 2)] [(2, 2)] [5804391] lane17_9Cuts 8 16 = true :=
  by decide +kernel

theorem lane17_9Table : hardAll true 81 (0) [5804391] = true :=
  by decide +kernel

theorem lane17_9Codes0 : codesOn true 81 (0) 0 4 lane17_9Cuts = true :=
  by decide +kernel

theorem lane17_9Codes : codes true 81 (0) lane17_9Cuts = true :=
  codes_all (n := 4) lane17_9Codes0 (by decide +kernel)

end AsIf.Trigamma
