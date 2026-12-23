import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 91, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane12_7Cuts : Marks := [([(2, .cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell)))], []),
  ([(2, .cols .cell .cell)], []),
  ([(2, .cols .cell (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell) (.cols .cell .cell)))], []),
  ([], []),
  ([(2, .cols .cell .cell)], [(5300846, 1097679792, 1)]),
  ([(2, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell)], [(6165213, 1094849927, 0)]),
  ([(2, .cols .cell .cell)], [(6357694, 1095479930, 0)]),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols .cell .cell)], []),
  ([(1, .cols .cell .cell), (2, .cols .cell .cell)], [(6931168, 1094794355, 0)]),
  ([(1, .cols .cell .cell)], []),
  ([(2, .cols (.cols .cell .cell) .cell)], []),
  ([(2, .cols (.cols .cell .cell) .cell)], [(7850743, 1094397159, 0)]),
  ([], [(8121012, 1095706454, 0)]),
  ([], [])]

theorem lane12_7Sweep : slices ⟨90, 153, 319, 170, 16, 11, 283, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 9 0) 9 7 16 9 260223 7 4096 512 8
  768 [(7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6), (7, 7)] [(7, 2)] [] lane12_7Cuts 16 32 = true :=
  by decide +kernel

theorem lane12_7Table : hardAll true 76 (0) [] = true :=
  by decide +kernel

theorem lane12_7Codes0 : codesOn true 76 (0) 0 6 lane12_7Cuts = true :=
  by decide +kernel

theorem lane12_7Codes : codes true 76 (0) lane12_7Cuts = true :=
  codes_all (n := 6) lane12_7Codes0 (by decide +kernel)

def lane12_8Cuts : Marks := [([], []),
  ([], []),
  ([], [(725805, 1093643889, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(2, .cols .cell .cell)], [(2364168, 1094134347, 1)]),
  ([], [(2696017, 1093262406, 1)]),
  ([], []),
  ([], [(3318758, 1092495759, 0)]),
  ([], []),
  ([], []),
  ([], [])]

theorem lane12_8Sweep : slices ⟨90, 153, 319, 170, 13, 11, 283, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 9 0) 9 7 13 9 260223 7 4096 768 8
  1024 [(7, 6), (7, 7)] [(7, 2)] [] lane12_8Cuts 0 16 = true :=
  by decide +kernel

theorem lane12_8Table : hardAll true 76 (0) [] = true :=
  by decide +kernel

theorem lane12_8Codes0 : codesOn true 76 (0) 0 4 lane12_8Cuts = true :=
  by decide +kernel

theorem lane12_8Codes : codes true 76 (0) lane12_8Cuts = true :=
  codes_all (n := 4) lane12_8Codes0 (by decide +kernel)

def lane12_9Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(6765495, 1092610187, 0)]),
  ([], []),
  ([], []),
  ([], [(7533360, 1093608766, 1)]),
  ([], []),
  ([], []),
  ([], [])]

theorem lane12_9Sweep : slices ⟨90, 153, 319, 170, 13, 11, 283, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 9 0) 9 7 13 9 260223 7 4096 768 8
  1024 [(7, 7)] [(7, 2)] [6136699] lane12_9Cuts 16 32 = true :=
  by decide +kernel

theorem lane12_9Table : hardAll true 76 (0) [6136699] = true :=
  by decide +kernel

theorem lane12_9Codes0 : codesOn true 76 (0) 0 2 lane12_9Cuts = true :=
  by decide +kernel

theorem lane12_9Codes : codes true 76 (0) lane12_9Cuts = true :=
  codes_all (n := 2) lane12_9Codes0 (by decide +kernel)

end AsIf.Trigamma
