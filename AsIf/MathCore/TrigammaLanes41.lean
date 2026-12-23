import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 41, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane6_10Cuts : Marks := [([(3, .cols .cell .cell), (4, .cols .cell .cell)], [(4213197, 1112420962, 3), (4217245, 1108379385, 2)]),
  ([(2, .cols .cell .cell), (3, .cols .cell (.cols .cell (.cols .cell .cell))), (4, .cols .cell (.cols .cell .cell))], []),
  ([(3, .cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))))), (4, .cols (.cols .cell (.cols (.cols .cell .cell)
  .cell)) .cell)], []),
  ([(2, .cols (.cols .cell .cell) .cell), (4, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(5917306, 1112194050, 3)])]

theorem lane6_10Sweep : slices ⟨90, 198, 411, 216, 16, 17, 328, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 11 0) 11 12 16 11 397311 2 64 16384
  14 32768 [(2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12)] [(12, 4)] [] lane6_10Cuts 8 12 = true :=
  by decide +kernel

theorem lane6_10Table : hardAll true 70 (0) [] = true :=
  by decide +kernel

theorem lane6_10Codes0 : codesOn true 70 (0) 0 3 lane6_10Cuts = true :=
  by decide +kernel

theorem lane6_10Codes : codes true 70 (0) lane6_10Cuts = true :=
  codes_all (n := 3) lane6_10Codes0 (by decide +kernel)

def lane6_11Cuts : Marks := [([(3, .cols .cell .cell), (4, .cols .cell .cell)], [(6322766, 1101640407, 0), (6441502, 1112314198, 3), (6573531, 1111145707, 3), (6711362,
  1105034484, 1)]),
  ([(1, .cols (.cols .cell .cell) .cell), (3, .cols .cell .cell), (4, .cols (.cols (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell)) .cell)
  .cell)], [(7240366, 1101586028, 0)]),
  ([(4, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell), (3, .cols .cell (.cols .cell (.cols .cell .cell))), (4, .cols .cell .cell)], [(8274380, 1115670247, 3)])]

theorem lane6_11Sweep : slices ⟨90, 198, 411, 216, 16, 17, 328, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 11 0) 11 12 16 11 397311 2 64 16384
  14 32768 [(2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12)] [(12, 4)] [] lane6_11Cuts 12 16 = true :=
  by decide +kernel

theorem lane6_11Table : hardAll true 70 (0) [] = true :=
  by decide +kernel

theorem lane6_11Codes0 : codesOn true 70 (0) 0 6 lane6_11Cuts = true :=
  by decide +kernel

theorem lane6_11Codes : codes true 70 (0) lane6_11Cuts = true :=
  codes_all (n := 6) lane6_11Codes0 (by decide +kernel)

def lane6_12Cuts : Marks := [([(4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([(1, .cols (.cols (.cols .cell .cell) .cell) .cell), (3, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([], [(1879360, 1095670086, 1)]),
  ([(3, .cols .cell (.cols .cell .cell)), (4, .cols .cell .cell)], [(2136476, 1097928044, 2), (2142407, 1095355947, 0)]),
  ([(3, .cols .cell (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell))], []),
  ([(2, .cols .cell .cell)], []),
  ([(3, .cols .cell .cell)], []),
  ([], [(3187082, 1096902284, 1)]),
  ([(4, .cols .cell .cell)], []),
  ([], []),
  ([(2, .cols .cell .cell)], [])]

theorem lane6_12Sweep : slices ⟨90, 169, 319, 170, 13, 17, 299, byLoss 113⟩ (poles 90 13) (bulk 90 13 10) (slow 90 9 0) 9 12 13 9 135167 1 64 32768 14
  49152 [(1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12)] [(12, 4)] [] lane6_12Cuts 0 16 = true :=
  by decide +kernel

theorem lane6_12Table : hardAll true 70 (0) [] = true :=
  by decide +kernel

theorem lane6_12Codes0 : codesOn true 70 (0) 0 4 lane6_12Cuts = true :=
  by decide +kernel

theorem lane6_12Codes : codes true 70 (0) lane6_12Cuts = true :=
  codes_all (n := 4) lane6_12Codes0 (by decide +kernel)

end AsIf.Trigamma
