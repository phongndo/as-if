import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 109, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane14_9Cuts : Marks := [([], []),
  ([(2, .cols .cell .cell)], []),
  ([], []),
  ([(1, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([(2, .cols .cell .cell)], [(7723239, 1092726823, 0)]),
  ([], [(8305904, 1092579821, 0)])]

theorem lane14_9Sweep : slices ⟨90, 198, 373, 197, 13, 9, 328, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 11 0) 10 5 13 10 523807 10 16384 192
  6 256 [(10, 4), (10, 5)] [(5, 2)] [4369117, 5263613] lane14_9Cuts 8 16 = true :=
  by decide +kernel

theorem lane14_9Table : hardAll true 78 (0) [4369117, 5263613] = true :=
  by decide +kernel

theorem lane14_9Codes0 : codesOn true 78 (0) 0 2 lane14_9Cuts = true :=
  by decide +kernel

theorem lane14_9Codes : codes true 78 (0) lane14_9Cuts = true :=
  codes_all (n := 2) lane14_9Codes0 (by decide +kernel)

def lane14_10Cuts : Marks := [([], [(189238, 1093704224, 0), (440078, 1092556147, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(2584339, 1092621356, 1)]),
  ([], [(2827060, 1093608852, 0)]),
  ([], []),
  ([], [])]

theorem lane14_10Sweep : slices ⟨90, 198, 373, 197, 13, 9, 328, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 11 0) 10 5 13 10 523807 10 16384
  256 6 320 [(10, 5)] [(5, 2)] [] lane14_10Cuts 0 8 = true :=
  by decide +kernel

theorem lane14_10Table : hardAll true 78 (0) [] = true :=
  by decide +kernel

theorem lane14_10Codes0 : codesOn true 78 (0) 0 4 lane14_10Cuts = true :=
  by decide +kernel

theorem lane14_10Codes : codes true 78 (0) lane14_10Cuts = true :=
  codes_all (n := 4) lane14_10Codes0 (by decide +kernel)

end AsIf.Trigamma
