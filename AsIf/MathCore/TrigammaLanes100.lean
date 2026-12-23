import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 100, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane13_9Cuts : Marks := [([], [(4471282, 1092498494, 0)]),
  ([], [(4943357, 1092480258, 0)]),
  ([], [(5518749, 1093496030, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7588253, 1093496041, 1)]),
  ([], [(8260082, 1092498513, 0), (8350155, 1092757916, 0)])]

theorem lane13_9Sweep : slices ⟨90, 198, 373, 197, 13, 10, 328, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 11 0) 10 6 13 10 523327 9 8192 384
  7 512 [(9, 6)] [(6, 2)] [] lane13_9Cuts 8 16 = true :=
  by decide +kernel

theorem lane13_9Table : hardAll true 77 (0) [] = true :=
  by decide +kernel

theorem lane13_9Codes0 : codesOn true 77 (0) 0 6 lane13_9Cuts = true :=
  by decide +kernel

theorem lane13_9Codes : codes true 77 (0) lane13_9Cuts = true :=
  codes_all (n := 6) lane13_9Codes0 (by decide +kernel)

def lane13_10Cuts : Marks := [([], []),
  ([], []),
  ([], [(1330730, 1092653102, 1)]),
  ([], []),
  ([], [(2114164, 1093909272, 0), (2226741, 1092757880, 1)]),
  ([], []),
  ([], [(3633782, 1093963645, 0)]),
  ([], [(4121098, 1092489124, 1)])]

theorem lane13_10Sweep : slices ⟨90, 198, 373, 197, 13, 10, 328, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 11 0) 10 6 13 10 523327 9 8192 512
  7 640 [(9, 6)] [(6, 2)] [] lane13_10Cuts 0 8 = true :=
  by decide +kernel

theorem lane13_10Table : hardAll true 77 (0) [] = true :=
  by decide +kernel

theorem lane13_10Codes0 : codesOn true 77 (0) 0 5 lane13_10Cuts = true :=
  by decide +kernel

theorem lane13_10Codes : codes true 77 (0) lane13_10Cuts = true :=
  codes_all (n := 5) lane13_10Codes0 (by decide +kernel)

end AsIf.Trigamma
