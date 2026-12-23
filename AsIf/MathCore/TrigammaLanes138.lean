import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 138, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane18_6Cuts : Marks := [([], [(255406, 1092888930, 0)]),
  ([(2, .cols .cell .cell)], []),
  ([], [(1474317, 1093431769, 1)]),
  ([], []),
  ([], [(2236495, 1092579851, 0)]),
  ([], []),
  ([], [(3254926, 1092888931, 0)]),
  ([], [(4085580, 1094255072, 1), (4085612, 1094255073, 1)])]

theorem lane18_6Sweep : slices ⟨90, 198, 335, 178, 13, 5, 328, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 11 0) 9 1 13 9 524257 14 262144 12 2
  16 [(14, 0), (14, 1)] [(1, 2)] [] lane18_6Cuts 0 8 = true :=
  by decide +kernel

theorem lane18_6Table : hardAll true 82 (0) [] = true :=
  by decide +kernel

theorem lane18_6Codes0 : codesOn true 82 (0) 0 6 lane18_6Cuts = true :=
  by decide +kernel

theorem lane18_6Codes : codes true 82 (0) lane18_6Cuts = true :=
  codes_all (n := 6) lane18_6Codes0 (by decide +kernel)

def lane18_7Cuts : Marks := [([], []),
  ([], []),
  ([], [(5580301, 1093431769, 1), (5580333, 1093431770, 1)]),
  ([], []),
  ([], []),
  ([], [(7159983, 1092579851, 0), (7160015, 1092579852, 0)]),
  ([], []),
  ([], [])]

theorem lane18_7Sweep : slices ⟨90, 198, 335, 178, 13, 5, 328, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 11 0) 9 1 13 9 524257 14 262144 12 2
  16 [(14, 1)] [(1, 2)] [] lane18_7Cuts 8 16 = true :=
  by decide +kernel

theorem lane18_7Table : hardAll true 82 (0) [] = true :=
  by decide +kernel

theorem lane18_7Codes0 : codesOn true 82 (0) 0 4 lane18_7Cuts = true :=
  by decide +kernel

theorem lane18_7Codes : codes true 82 (0) lane18_7Cuts = true :=
  codes_all (n := 4) lane18_7Codes0 (by decide +kernel)

def lane18_8Cuts : Marks := [([(1, .cols .cell .cell)], []),
  ([], []),
  ([], [(1474291, 1093431768, 0)]),
  ([], []),
  ([], [(2236497, 1092579851, 1)]),
  ([], []),
  ([], [(3254898, 1092888930, 0), (3254930, 1092888931, 0), (3575984, 1092479460, 1)]),
  ([], [])]

theorem lane18_8Sweep : slices ⟨90, 198, 335, 178, 13, 5, 328, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 11 0) 9 1 13 9 524257 14 262144 16 2
  20 [(14, 0), (14, 1)] [(1, 2)] [] lane18_8Cuts 0 8 = true :=
  by decide +kernel

theorem lane18_8Table : hardAll true 82 (0) [] = true :=
  by decide +kernel

theorem lane18_8Codes0 : codesOn true 82 (0) 0 5 lane18_8Cuts = true :=
  by decide +kernel

theorem lane18_8Codes : codes true 82 (0) lane18_8Cuts = true :=
  codes_all (n := 5) lane18_8Codes0 (by decide +kernel)

end AsIf.Trigamma
