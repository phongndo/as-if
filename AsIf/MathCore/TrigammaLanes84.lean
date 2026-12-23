import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 84, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane11_12Cuts : Marks := [([], []),
  ([(2, .cols .cell (.cols .cell .cell))], [(289627, 1098682917, 0)]),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([], []),
  ([], []),
  ([], [(1592270, 1100131310, 0)]),
  ([], [(1956752, 1099356891, 0)]),
  ([], []),
  ([(2, .cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols (.cols .cell (.cols (.cols (.rows .cell .cell) .cell) .cell)) .cell)))))], []),
  ([(1, .cols .cell (.cols (.cols .cell .cell) .cell))], []),
  ([], []),
  ([(1, .cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell))], []),
  ([(1, .cols (.cols .cell .cell) .cell)], [(3451445, 1094694559, 1), (3578484, 1095306999, 1)]),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell))], [])]

theorem lane11_12Sweep : slices ⟨90, 153, 319, 170, 16, 12, 283, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 9 0) 9 8 16 9 258303 6 2048 2560 9
  3072 [(5, 0), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7), (6, 8)] [(8, 2)] [] lane11_12Cuts 0 16 = true :=
  by decide +kernel

theorem lane11_12Table : hardAll true 75 (0) [] = true :=
  by decide +kernel

theorem lane11_12Codes0 : codesOn true 75 (0) 0 5 lane11_12Cuts = true :=
  by decide +kernel

theorem lane11_12Codes : codes true 75 (0) lane11_12Cuts = true :=
  codes_all (n := 5) lane11_12Codes0 (by decide +kernel)

def lane11_13Cuts : Marks := [([], [(4307603, 1095648483, 1)]),
  ([], []),
  ([], []),
  ([], [(5110562, 1097645905, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell))) .cell)], []),
  ([], []),
  ([], []),
  ([(1, .cols .cell (.cols .cell .cell))], [(6032227, 1098842151, 0)]),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([], []),
  ([], [(7134015, 1098153398, 0)]),
  ([], [(7481919, 1094785049, 1)]),
  ([], []),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([], [(8321669, 1095490859, 1)])]

theorem lane11_13Sweep : slices ⟨90, 153, 319, 170, 16, 12, 283, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 9 0) 9 8 16 9 258303 6 2048 2560 9
  3072 [(6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7), (6, 8)] [(8, 2)] [] lane11_13Cuts 16 32 = true :=
  by decide +kernel

theorem lane11_13Table : hardAll true 75 (0) [] = true :=
  by decide +kernel

theorem lane11_13Codes0 : codesOn true 75 (0) 0 6 lane11_13Cuts = true :=
  by decide +kernel

theorem lane11_13Codes : codes true 75 (0) lane11_13Cuts = true :=
  codes_all (n := 6) lane11_13Codes0 (by decide +kernel)

end AsIf.Trigamma
