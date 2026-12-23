import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 49, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane7_10Cuts : Marks := [([(2, .cols .cell (.cols .cell .cell))], []),
  ([(2, .cols (.cols (.cols (.cols .cell (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell))) .cell) .cell) .cell), (3, .cols .cell .cell)],
  [(414142, 1096680030, 1)]),
  ([], [(611677, 1095915679, 1)]),
  ([(3, .cols .cell .cell)], []),
  ([], []),
  ([(2, .cols .cell (.cols .cell .cell))], []),
  ([], [(1786687, 1100101776, 2)]),
  ([(2, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell)], [(1917839, 1100034429, 2), (1922023, 1096210986, 1)]),
  ([(3, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell)], []),
  ([(1, .cols .cell .cell)], [(2774229, 1096022074, 1)]),
  ([], []),
  ([(2, .cols .cell (.cols .cell .cell))], [(3293618, 1100451838, 2)]),
  ([], [(3625625, 1096490710, 1)]),
  ([], []),
  ([], [])]

theorem lane7_10Sweep : slices ⟨90, 156, 343, 182, 14, 16, 286, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 9 12 14 9 200703 2 128 16384
  13 24576 [(2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12)] [(11, 1), (12, 1), (11, 1)] [1464074, 2510243, 3885612]
  lane7_10Cuts 0 16 = true :=
  by decide +kernel

theorem lane7_10Table : hardAll true 71 (0) [1464074, 2510243, 3885612] = true :=
  by decide +kernel

theorem lane7_10Codes0 : codesOn true 71 (0) 0 8 lane7_10Cuts = true :=
  by decide +kernel

theorem lane7_10Codes : codes true 71 (0) lane7_10Cuts = true :=
  codes_all (n := 8) lane7_10Codes0 (by decide +kernel)

def lane7_11Cuts : Marks := [([(3, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([(2, .cols .cell (.cols .cell .cell)), (3, .cols .cell .cell)], []),
  ([(2, .cols (.cols .cell (.cols .cell .cell)) .cell), (3, .cols .cell .cell)], [(5592322, 1095988328, 1)]),
  ([], []),
  ([(3, .cols .cell .cell)], []),
  ([], [(6444007, 1096213008, 1)]),
  ([(2, .cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell))], []),
  ([], [(6839886, 1094467647, 0)]),
  ([(2, .cols .cell (.cols .cell .cell))], []),
  ([(2, .cols .cell .cell), (3, .cols .cell .cell)], [(7363625, 1094766680, 0), (7560490, 1094623326, 0)]),
  ([(2, .cols (.cols (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)) .cell) .cell)], []),
  ([], []),
  ([(2, .cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell))], [])]

theorem lane7_11Sweep : slices ⟨90, 156, 343, 182, 14, 16, 286, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 9 12 14 9 200703 2 128 16384
  13 24576 [(2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12)] [(11, 1), (12, 1), (11, 1)] [5262913] lane7_11Cuts 16 32 = true :=
  by decide +kernel

theorem lane7_11Table : hardAll true 71 (0) [5262913] = true :=
  by decide +kernel

theorem lane7_11Codes0 : codesOn true 71 (0) 0 5 lane7_11Cuts = true :=
  by decide +kernel

theorem lane7_11Codes : codes true 71 (0) lane7_11Cuts = true :=
  codes_all (n := 5) lane7_11Codes0 (by decide +kernel)

end AsIf.Trigamma
