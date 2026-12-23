import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 117, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane15_8Cuts : Marks := [([], []),
  ([], []),
  ([], [(1074036, 1092707149, 0), (1144440, 1092579826, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3356258, 1094019348, 1)]),
  ([], [(3984225, 1094134525, 1)])]

theorem lane15_8Sweep : slices ⟨90, 198, 373, 197, 13, 8, 328, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 11 0) 10 4 13 10 524047 11 32768 96
  5 128 [(11, 4)] [(4, 2)] [2466660] lane15_8Cuts 0 8 = true :=
  by decide +kernel

theorem lane15_8Table : hardAll true 79 (0) [2466660] = true :=
  by decide +kernel

theorem lane15_8Codes0 : codesOn true 79 (0) 0 4 lane15_8Cuts = true :=
  by decide +kernel

theorem lane15_8Codes : codes true 79 (0) lane15_8Cuts = true :=
  codes_all (n := 4) lane15_8Codes0 (by decide +kernel)

def lane15_9Cuts : Marks := [([], []),
  ([], [(4801389, 1093063116, 1), (4880995, 1093909353, 1), (5052529, 1092838192, 0)]),
  ([], [(5622904, 1092579834, 0)]),
  ([], [(5973856, 1094255057, 1)]),
  ([], []),
  ([], [(6875237, 1093704269, 1)]),
  ([], [(7526246, 1093608884, 1)]),
  ([], [])]

theorem lane15_9Sweep : slices ⟨90, 198, 373, 197, 13, 8, 328, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 11 0) 10 4 13 10 524047 11 32768 96
  5 128 [(11, 4)] [(4, 2)] [] lane15_9Cuts 8 16 = true :=
  by decide +kernel

theorem lane15_9Table : hardAll true 79 (0) [] = true :=
  by decide +kernel

theorem lane15_9Codes0 : codesOn true 79 (0) 0 7 lane15_9Cuts = true :=
  by decide +kernel

theorem lane15_9Codes : codes true 79 (0) lane15_9Cuts = true :=
  codes_all (n := 7) lane15_9Codes0 (by decide +kernel)

end AsIf.Trigamma
