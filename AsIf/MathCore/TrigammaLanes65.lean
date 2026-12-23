import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 65, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane9_9Cuts : Marks := [([(3, .cols .cell .cell), (5, .cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell))], []),
  ([(4, .cols .cell .cell)], [(4526066, 1100923269, 0)]),
  ([], []),
  ([(3, .cols (.cols .cell .cell) .cell), (4, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([(5, .cols .cell (.cols .cell .cell))], []),
  ([(4, .cols (.cols .cell .cell) .cell)], []),
  ([(3, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([], []),
  ([(3, .cols (.cols .cell (.cols .cell .cell)) .cell), (4, .cols .cell .cell), (5, .cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell)],
  [(6557266, 1102900008, 1), (6638856, 1105040314, 1)]),
  ([(3, .cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell))], [(6835422, 1105360840, 2)]),
  ([(4, .cols .cell .cell), (5, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols .cell .cell))], [(7245380, 1102978950, 1)]),
  ([(4, .cols .cell .cell), (5, .cols .cell (.cols .cell .cell))], [(7588681, 1108256531, 2)]),
  ([(3, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([], [])]

theorem lane9_9Sweep : slices ⟨90, 153, 319, 170, 14, 14, 283, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 9 9 14 9 246271 4 512 2048 11
  4096 [(4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9)] [(8, 1), (9, 3), (8, 1)] [] lane9_9Cuts 16 32 = true :=
  by decide +kernel

theorem lane9_9Table : hardAll true 73 (0) [] = true :=
  by decide +kernel

theorem lane9_9Codes0 : codesOn true 73 (0) 0 6 lane9_9Cuts = true :=
  by decide +kernel

theorem lane9_9Codes : codes true 73 (0) lane9_9Cuts = true :=
  codes_all (n := 6) lane9_9Codes0 (by decide +kernel)

def lane9_10Cuts : Marks := [([(2, .cols (.cols .cell .cell) (.cols (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)) .cell))], [(217244, 1100283217, 1)]),
  ([(2, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell)], [(693602, 1095888712, 0)]),
  ([(1, .cols .cell .cell), (2, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell)], []),
  ([(2, .cols (.cols .cell .cell) .cell)], []),
  ([(2, .cols .cell .cell)], []),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols .cell .cell)], []),
  ([(2, .cols .cell (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell))], []),
  ([(2, .cols .cell (.cols (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)) .cell))], []),
  ([(2, .cols (.cols .cell .cell) .cell)], [(2756850, 1099989570, 1), (2790672, 1096144384, 0)]),
  ([(2, .cols (.cols .cell .cell) .cell)], [(2986006, 1100780733, 1)]),
  ([], []),
  ([(2, .cols .cell .cell)], []),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell)], [(4133435, 1099020471, 1)])]

theorem lane9_10Sweep : slices ⟨90, 153, 331, 176, 16, 14, 283, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 9 0) 9 10 16 9 246783 4 512 4096 11
  6144 [(4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10)] [(10, 2)] [] lane9_10Cuts 0 16 = true :=
  by decide +kernel

theorem lane9_10Table : hardAll true 73 (0) [] = true :=
  by decide +kernel

theorem lane9_10Codes0 : codesOn true 73 (0) 0 6 lane9_10Cuts = true :=
  by decide +kernel

theorem lane9_10Codes : codes true 73 (0) lane9_10Cuts = true :=
  codes_all (n := 6) lane9_10Codes0 (by decide +kernel)

end AsIf.Trigamma
