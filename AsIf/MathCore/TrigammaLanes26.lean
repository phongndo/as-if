import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 26, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane4_11Cuts : Marks := [([(2, .cols .cell .cell)], [(4334859, 1099792839, 3)]),
  ([(3, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols .cell .cell)), (4, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell), (4, .cols .cell .cell)], [(5396496, 1098428897, 2)]),
  ([], [(5932464, 1096890331, 1)]),
  ([(1, .cols (.cols .cell .cell) .cell), (3, .cols (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols .cell (.cols .cell .cell))) .cell)],
  [(6450228, 1097704611, 2)]),
  ([(3, .cols (.cols .cell (.cols .cell .cell)) .cell), (4, .cols .cell .cell)], [(6960479, 1099399923, 3)]),
  ([(2, .cols .cell .cell), (4, .cols .cell .cell)], [(7481923, 1099666159, 3), (7518037, 1095595769, 1), (7536235, 1094245600, 0)]),
  ([(3, .cols .cell (.cols .cell .cell)), (4, .cols .cell .cell)], [(8023185, 1097695650, 2), (8045486, 1095323772, 0)])]

theorem lane4_11Sweep : slices ⟨90, 198, 367, 194, 13, 19, 328, byLoss 113⟩ (poles 90 13) (bulk 90 13 10) (slow 90 11 0) 5 14 13 5 16383 0 16 131072
  16 196608 [(0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(14, 4)] [] lane4_11Cuts 8 16 = true :=
  by decide +kernel

theorem lane4_11Table : hardAll true 68 (0) [] = true :=
  by decide +kernel

theorem lane4_11Codes0 : codesOn true 68 (0) 0 10 lane4_11Cuts = true :=
  by decide +kernel

theorem lane4_11Codes : codes true 68 (0) lane4_11Cuts = true :=
  codes_all (n := 10) lane4_11Codes0 (by decide +kernel)

def lane4_12Cuts : Marks := [([], [(222732, 1093016871, 1)]),
  ([], [(755335, 1092788848, 0), (766593, 1092568740, 0)]),
  ([], [(1268993, 1093098992, 1)]),
  ([], [(1834046, 1092427383, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3905926, 1092695693, 0), (3920951, 1092482567, 0)])]

theorem lane4_12Sweep : slices ⟨90, 198, 391, 206, 13, 19, 328, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 11 0) 6 15 13 6 32767 0 16 196608
  16 262144 [(0, 15)] [(15, 2)] [] lane4_12Cuts 0 8 = true :=
  by decide +kernel

theorem lane4_12Table : hardAll true 68 (0) [] = true :=
  by decide +kernel

theorem lane4_12Codes0 : codesOn true 68 (0) 0 7 lane4_12Cuts = true :=
  by decide +kernel

theorem lane4_12Codes : codes true 68 (0) lane4_12Cuts = true :=
  codes_all (n := 7) lane4_12Codes0 (by decide +kernel)

def lane4_13Cuts : Marks := [([], []),
  ([], [(4960873, 1092587079, 0)]),
  ([], []),
  ([(1, .cols .cell .cell)], [(5997803, 1092819802, 0), (6011896, 1092555505, 0), (6023738, 1092453556, 0)]),
  ([], [(6503209, 1093447200, 1)]),
  ([], []),
  ([], [(7554474, 1093339359, 1)]),
  ([], [])]

theorem lane4_13Sweep : slices ⟨90, 198, 391, 206, 13, 19, 328, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 11 0) 6 15 13 6 32767 0 16 196608
  16 262144 [(0, 14), (0, 15)] [(15, 2)] [] lane4_13Cuts 8 16 = true :=
  by decide +kernel

theorem lane4_13Table : hardAll true 68 (0) [] = true :=
  by decide +kernel

theorem lane4_13Codes0 : codesOn true 68 (0) 0 6 lane4_13Cuts = true :=
  by decide +kernel

theorem lane4_13Codes : codes true 68 (0) lane4_13Cuts = true :=
  codes_all (n := 6) lane4_13Codes0 (by decide +kernel)

end AsIf.Trigamma
