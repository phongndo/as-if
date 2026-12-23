import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 59, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane8_14Cuts : Marks := [([], [(214439, 1092677236, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1688897, 1092650069, 1)]),
  ([], [(1885954, 1092788421, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane8_14Sweep : slices ⟨90, 153, 319, 170, 13, 15, 283, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 9 0) 9 11 13 9 231423 3 256 16384
  12 20480 [(3, 11)] [(11, 2)] [] lane8_14Cuts 0 16 = true :=
  by decide +kernel

theorem lane8_14Table : hardAll true 72 (0) [] = true :=
  by decide +kernel

theorem lane8_14Codes0 : codesOn true 72 (0) 0 3 lane8_14Cuts = true :=
  by decide +kernel

theorem lane8_14Codes : codes true 72 (0) lane8_14Cuts = true :=
  codes_all (n := 3) lane8_14Codes0 (by decide +kernel)

def lane8_15Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(5555942, 1092779440, 1)]),
  ([(1, .cols .cell .cell)], []),
  ([(1, .cols .cell (.cols (.cols .cell .cell) .cell))], []),
  ([], []),
  ([], []),
  ([], [(6835169, 1093409267, 0)]),
  ([], [(7291862, 1092569551, 1)]),
  ([], [(7390151, 1092566750, 1), (7424008, 1092890052, 0)]),
  ([], [(7817517, 1093020502, 0)]),
  ([], []),
  ([], [])]

theorem lane8_15Sweep : slices ⟨90, 153, 319, 170, 13, 15, 283, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 9 0) 9 11 13 9 231423 3 256 16384
  12 20480 [(3, 8), (3, 9), (3, 10), (3, 11)] [(11, 2)] [5197466] lane8_15Cuts 16 32 = true :=
  by decide +kernel

theorem lane8_15Table : hardAll true 72 (0) [5197466] = true :=
  by decide +kernel

theorem lane8_15Codes0 : codesOn true 72 (0) 0 6 lane8_15Cuts = true :=
  by decide +kernel

theorem lane8_15Codes : codes true 72 (0) lane8_15Cuts = true :=
  codes_all (n := 6) lane8_15Codes0 (by decide +kernel)

def lane8_16Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [(807464, 1094837019, 2)]),
  ([], []),
  ([], []),
  ([], []),
  ([(1, .cols (.cols (.cols .cell .cell) .cell) .cell)], []),
  ([(1, .cols (.cols (.cols .cell .cell) .cell) .cell)], []),
  ([], []),
  ([], []),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols .cell .cell)], []),
  ([], [(3364488, 1096419379, 2)]),
  ([(3, .cols .cell (.cols .cell .cell))], [(3661547, 1100344924, 0)]),
  ([], []),
  ([], [(4184137, 1097238927, 1)])]

theorem lane8_16Sweep : slices ⟨90, 153, 319, 170, 14, 15, 283, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 9 11 14 9 231423 3 256 20480
  12 24576 [(3, 7), (3, 8), (3, 9), (3, 10), (3, 11)] [(11, 1), (10, 2)] [] lane8_16Cuts 0 16 = true :=
  by decide +kernel

theorem lane8_16Table : hardAll true 72 (0) [] = true :=
  by decide +kernel

theorem lane8_16Codes0 : codesOn true 72 (0) 0 4 lane8_16Cuts = true :=
  by decide +kernel

theorem lane8_16Codes : codes true 72 (0) lane8_16Cuts = true :=
  codes_all (n := 4) lane8_16Codes0 (by decide +kernel)

end AsIf.Trigamma
