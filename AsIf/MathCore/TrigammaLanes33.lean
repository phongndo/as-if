import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 33, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane5_10Cuts : Marks := [([(3, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell), (3, .cols .cell .cell)], []),
  ([], []),
  ([], [(866881, 1097434426, 1)]),
  ([(2, .cols .cell .cell), (3, .cols .cell .cell)], []),
  ([], []),
  ([(2, .cols (.cols .cell (.cols .cell .cell)) .cell)], [(1641018, 1100243869, 2)]),
  ([], []),
  ([(3, .cols .cell .cell)], []),
  ([], [(2427794, 1100170034, 2)]),
  ([(2, .cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell))], []),
  ([], [(2967045, 1096718220, 1), (2969166, 1096261956, 1)]),
  ([(2, .cols (.cols (.cols (.cols .cell .cell) (.cols (.cols (.cols .cell .cell) .cell) .cell)) .cell) .cell), (3, .cols .cell .cell)], []),
  ([], [(3504934, 1094385846, 0)]),
  ([(2, .cols .cell (.cols .cell .cell)), (3, .cols .cell .cell)], []),
  ([(2, .cols (.cols .cell (.cols .cell .cell)) .cell)], [])]

theorem lane5_10Sweep : slices ⟨90, 182, 395, 208, 14, 18, 312, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 5 14 14 5 16383 0 32 65536 15
  98304 [(0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(13, 1), (14, 1), (13, 1)] [341631, 3745512] lane5_10Cuts 0 16 = true :=
  by decide +kernel

theorem lane5_10Table : hardAll true 69 (0) [341631, 3745512] = true :=
  by decide +kernel

theorem lane5_10Codes0 : codesOn true 69 (0) 0 6 lane5_10Cuts = true :=
  by decide +kernel

theorem lane5_10Codes : codes true 69 (0) lane5_10Cuts = true :=
  codes_all (n := 6) lane5_10Codes0 (by decide +kernel)

def lane5_11Cuts : Marks := [([(2, .cols (.cols (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell)) .cell) .cell)], [(4270992, 1098482376, 1)]),
  ([], [(4534295, 1098144289, 1)]),
  ([], [(4800353, 1097117528, 1)]),
  ([(2, .cols (.cols (.cols (.cols .cell (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell))) .cell) .cell) .cell), (3, .cols .cell .cell)],
  []),
  ([(2, .cols (.cols .cell .cell) .cell), (3, .cols .cell (.cols .cell (.cols .cell .cell)))], [(5322243, 1097727293, 1)]),
  ([], [(5578269, 1099252071, 2)]),
  ([], [(5858507, 1095213182, 0), (5863623, 1094467742, 0)]),
  ([(2, .cols .cell (.cols .cell .cell))], [(6101015, 1099530165, 2), (6125606, 1094489157, 0)]),
  ([(3, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell)], [(6638059, 1096504303, 1)]),
  ([], [(6903494, 1095841456, 1)]),
  ([], []),
  ([(2, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([(2, .cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell))], []),
  ([], [(7940814, 1098545500, 1)]),
  ([], [(8205469, 1097827051, 1)])]

theorem lane5_11Sweep : slices ⟨90, 182, 395, 208, 14, 18, 312, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 5 14 14 5 16383 0 32 65536 15
  98304 [(0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(13, 1), (14, 1), (13, 1)] [4796652, 6113519, 6115435]
  lane5_11Cuts 16 32 = true :=
  by decide +kernel

theorem lane5_11Table : hardAll true 69 (0) [4796652, 6113519, 6115435] = true :=
  by decide +kernel

theorem lane5_11Codes0 : codesOn true 69 (0) 0 13 lane5_11Cuts = true :=
  by decide +kernel

theorem lane5_11Codes : codes true 69 (0) lane5_11Cuts = true :=
  codes_all (n := 13) lane5_11Codes0 (by decide +kernel)

end AsIf.Trigamma
