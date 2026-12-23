import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 35, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane5_15Cuts : Marks := [([], []),
  ([], [(4592015, 1092488588, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(6451793, 1093846226, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane5_15Sweep : slices ⟨90, 169, 367, 194, 13, 18, 299, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 9 0) 5 14 13 5 16383 0 32 131072 15
  163840 [(0, 14)] [(14, 2)] [] lane5_15Cuts 16 32 = true :=
  by decide +kernel

theorem lane5_15Table : hardAll true 69 (0) [] = true :=
  by decide +kernel

theorem lane5_15Codes0 : codesOn true 69 (0) 0 2 lane5_15Cuts = true :=
  by decide +kernel

theorem lane5_15Codes : codes true 69 (0) lane5_15Cuts = true :=
  codes_all (n := 2) lane5_15Codes0 (by decide +kernel)

def lane5_16Cuts : Marks := [([], []),
  ([(2, .cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))], []),
  ([], []),
  ([], []),
  ([], []),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([], [(1751698, 1096749437, 2)]),
  ([], []),
  ([(2, .cols .cell (.cols .cell (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell)))], []),
  ([], []),
  ([], [(2792769, 1095293806, 2)]),
  ([], [(3050035, 1094564132, 2)]),
  ([], []),
  ([(1, .cols .cell .cell)], []),
  ([], []),
  ([], [])]

theorem lane5_16Sweep : slices ⟨90, 182, 395, 208, 14, 18, 312, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 5 14 14 5 16383 0 32 163840 15
  196608 [(0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(14, 1), (13, 2)] [] lane5_16Cuts 0 16 = true :=
  by decide +kernel

theorem lane5_16Table : hardAll true 69 (0) [] = true :=
  by decide +kernel

theorem lane5_16Codes0 : codesOn true 69 (0) 0 3 lane5_16Cuts = true :=
  by decide +kernel

theorem lane5_16Codes : codes true 69 (0) lane5_16Cuts = true :=
  codes_all (n := 3) lane5_16Codes0 (by decide +kernel)

end AsIf.Trigamma
