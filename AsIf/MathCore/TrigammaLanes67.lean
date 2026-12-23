import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 67, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane9_14Cuts : Marks := [([], []),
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
  ([], [(3481701, 1092481899, 1)]),
  ([], []),
  ([], [])]

theorem lane9_14Sweep : slices ⟨90, 153, 319, 170, 13, 14, 283, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 9 0) 9 10 13 9 246783 4 512 8192 11
  10240 [(4, 10)] [(10, 2)] [189585] lane9_14Cuts 0 16 = true :=
  by decide +kernel

theorem lane9_14Table : hardAll true 73 (0) [189585] = true :=
  by decide +kernel

theorem lane9_14Codes0 : codesOn true 73 (0) 0 1 lane9_14Cuts = true :=
  by decide +kernel

theorem lane9_14Codes : codes true 73 (0) lane9_14Cuts = true :=
  codes_all (n := 1) lane9_14Codes0 (by decide +kernel)

def lane9_15Cuts : Marks := [([], [(4334453, 1092781950, 1)]),
  ([], [(4563985, 1092901687, 0)]),
  ([], []),
  ([], [(5021987, 1092510471, 1)]),
  ([], []),
  ([], [(5611875, 1092526337, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(1, .cols .cell .cell)], []),
  ([], []),
  ([], [(7577666, 1092480045, 1), (7578882, 1093129838, 0)]),
  ([], []),
  ([], []),
  ([], [])]

theorem lane9_15Sweep : slices ⟨90, 153, 319, 170, 13, 14, 283, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 9 0) 9 10 13 9 246783 4 512 8192 11
  10240 [(4, 9), (4, 10)] [(10, 2)] [] lane9_15Cuts 16 32 = true :=
  by decide +kernel

theorem lane9_15Table : hardAll true 73 (0) [] = true :=
  by decide +kernel

theorem lane9_15Codes0 : codesOn true 73 (0) 0 6 lane9_15Cuts = true :=
  by decide +kernel

theorem lane9_15Codes : codes true 73 (0) lane9_15Cuts = true :=
  codes_all (n := 6) lane9_15Codes0 (by decide +kernel)

def lane9_16Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([(1, .cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell))], []),
  ([], []),
  ([], []),
  ([], [(2238689, 1094722417, 1), (2337253, 1095361619, 1)]),
  ([], [(2518274, 1098179457, 0)]),
  ([], [(2796621, 1097401522, 0)]),
  ([], [(3008766, 1094788399, 1)]),
  ([], []),
  ([], [(3485194, 1099205290, 0)]),
  ([], []),
  ([], [(4025649, 1098397881, 0)])]

theorem lane9_16Sweep : slices ⟨90, 153, 331, 176, 16, 14, 283, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 9 0) 9 10 16 9 246783 4 512 10240
  11 12288 [(4, 6), (4, 7), (4, 8), (4, 9), (4, 10)] [(10, 2)] [] lane9_16Cuts 0 16 = true :=
  by decide +kernel

theorem lane9_16Table : hardAll true 73 (0) [] = true :=
  by decide +kernel

theorem lane9_16Codes0 : codesOn true 73 (0) 0 7 lane9_16Cuts = true :=
  by decide +kernel

theorem lane9_16Codes : codes true 73 (0) lane9_16Cuts = true :=
  codes_all (n := 7) lane9_16Codes0 (by decide +kernel)

end AsIf.Trigamma
