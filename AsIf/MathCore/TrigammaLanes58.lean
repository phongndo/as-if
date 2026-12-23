import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 58, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane8_11Cuts : Marks := [([(2, .cols .cell (.cols .cell .cell))], [(4204753, 1096710060, 1)]),
  ([(2, .cols (.cols .cell (.cols .cell .cell)) .cell)], [(4566463, 1094867326, 0)]),
  ([], []),
  ([(1, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell)], []),
  ([], []),
  ([], [(5941160, 1097268819, 1)]),
  ([], [(6040240, 1095918621, 1)]),
  ([], []),
  ([], []),
  ([(2, .cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols .cell .cell)) .cell)], []),
  ([(2, .cols .cell (.cols .cell .cell))], []),
  ([(3, .cols (.cols (.cols .cell (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell) .cell)) .cell) .cell)], [(7548147, 1095115743,
  0)]),
  ([(2, .cols .cell (.cols .cell .cell))], [(7644755, 1097983078, 1), (7778118, 1094438007, 0)]),
  ([(2, .cols (.cols .cell (.cols .cell .cell)) .cell)], [(8103498, 1098003126, 1)]),
  ([], [(8302398, 1094446304, 0)])]

theorem lane8_11Sweep : slices ⟨90, 153, 319, 170, 14, 15, 283, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 9 11 14 9 231423 3 256 8192 12
  12288 [(3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11)] [(10, 1), (11, 1), (10, 1)] [5744510] lane8_11Cuts 16 32 =
  true :=
  by decide +kernel

theorem lane8_11Table : hardAll true 72 (0) [5744510] = true :=
  by decide +kernel

theorem lane8_11Codes0 : codesOn true 72 (0) 0 9 lane8_11Cuts = true :=
  by decide +kernel

theorem lane8_11Codes : codes true 72 (0) lane8_11Cuts = true :=
  codes_all (n := 9) lane8_11Codes0 (by decide +kernel)

def lane8_12Cuts : Marks := [([], []),
  ([(2, .cols .cell .cell)], []),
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
  ([], [(3161001, 1092594801, 0), (3389338, 1092929032, 1)]),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([], [])]

theorem lane8_12Sweep : slices ⟨90, 153, 319, 170, 13, 15, 283, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 9 0) 9 11 13 9 231423 3 256 12288
  12 16384 [(3, 9), (3, 10), (3, 11)] [(11, 2)] [734915] lane8_12Cuts 0 16 = true :=
  by decide +kernel

theorem lane8_12Table : hardAll true 72 (0) [734915] = true :=
  by decide +kernel

theorem lane8_12Codes0 : codesOn true 72 (0) 0 2 lane8_12Cuts = true :=
  by decide +kernel

theorem lane8_12Codes : codes true 72 (0) lane8_12Cuts = true :=
  codes_all (n := 2) lane8_12Codes0 (by decide +kernel)

def lane8_13Cuts : Marks := [([], [(4239437, 1094179202, 1), (4272296, 1094095278, 1)]),
  ([], [(4471430, 1092666049, 0)]),
  ([], []),
  ([], []),
  ([], [(5320869, 1094098208, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([(1, .cols .cell .cell)], [(6340341, 1092483916, 0), (6501806, 1093170622, 1)]),
  ([], [(6632725, 1093257383, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(2, .cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell))], [(8173654, 1092852386, 0)])]

theorem lane8_13Sweep : slices ⟨90, 153, 319, 170, 13, 15, 283, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 9 0) 9 11 13 9 231423 3 256 12288
  12 16384 [(3, 7), (3, 8), (3, 9), (3, 10), (3, 11)] [(11, 2)] [] lane8_13Cuts 16 32 = true :=
  by decide +kernel

theorem lane8_13Table : hardAll true 72 (0) [] = true :=
  by decide +kernel

theorem lane8_13Codes0 : codesOn true 72 (0) 0 8 lane8_13Cuts = true :=
  by decide +kernel

theorem lane8_13Codes : codes true 72 (0) lane8_13Cuts = true :=
  codes_all (n := 8) lane8_13Codes0 (by decide +kernel)

end AsIf.Trigamma
