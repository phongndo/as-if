import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 93, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane12_13Cuts : Marks := [([], []),
  ([(1, .cols (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))) .cell)], []),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([], []),
  ([], []),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([], []),
  ([(1, .cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell))], []),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([], []),
  ([(1, .cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell))], []),
  ([], [(8015132, 1094721652, 1)]),
  ([(1, .cols .cell (.cols .cell .cell))], [])]

theorem lane12_13Sweep : slices ⟨90, 153, 319, 170, 16, 11, 283, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 9 0) 9 7 16 9 260223 7 4096 1280 8
  1536 [(7, 2), (7, 3), (7, 4), (7, 5), (7, 6), (7, 7)] [(7, 2)] [5760505] lane12_13Cuts 16 32 = true :=
  by decide +kernel

theorem lane12_13Table : hardAll true 76 (0) [5760505] = true :=
  by decide +kernel

theorem lane12_13Codes0 : codesOn true 76 (0) 0 1 lane12_13Cuts = true :=
  by decide +kernel

theorem lane12_13Codes : codes true 76 (0) lane12_13Cuts = true :=
  codes_all (n := 1) lane12_13Codes0 (by decide +kernel)

def lane12_14Cuts : Marks := [([], []),
  ([(3, .cols .cell (.cols .cell .cell)), (5, .cols .cell .cell)], []),
  ([], [(693856, 1105100867, 3)]),
  ([(5, .cols .cell .cell)], [(794226, 1106262741, 3)]),
  ([(3, .cols .cell .cell)], [(1164864, 1103376309, 3)]),
  ([(5, .cols .cell .cell)], [(1470075, 1106906084, 3)]),
  ([(5, .cols .cell .cell)], [(1693240, 1103002111, 4)]),
  ([], []),
  ([(3, .cols (.cols .cell (.cols .cell .cell)) .cell), (4, .cols .cell (.cols .cell .cell))], []),
  ([(3, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([(5, .cols .cell .cell)], []),
  ([], []),
  ([(3, .cols .cell (.cols .cell .cell)), (5, .cols .cell .cell)], [(3241692, 1112701140, 1)]),
  ([], []),
  ([(3, .cols .cell .cell)], [(3860039, 1103721044, 3)]),
  ([], [(4007504, 1104189705, 3)])]

theorem lane12_14Sweep : slices ⟨90, 153, 319, 170, 14, 11, 283, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 9 6 14 9 260159 7 4096 1536 8
  1792 [(7, 3), (7, 4), (7, 5), (7, 6)] [(6, 3), (5, 2)] [] lane12_14Cuts 0 16 = true :=
  by decide +kernel

theorem lane12_14Table : hardAll true 76 (0) [] = true :=
  by decide +kernel

theorem lane12_14Codes0 : codesOn true 76 (0) 0 8 lane12_14Cuts = true :=
  by decide +kernel

theorem lane12_14Codes : codes true 76 (0) lane12_14Cuts = true :=
  codes_all (n := 8) lane12_14Codes0 (by decide +kernel)

end AsIf.Trigamma
