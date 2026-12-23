import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 73, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane10_9Cuts : Marks := [([(4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([], [(4785732, 1106057791, 2), (4785783, 1105237511, 2)]),
  ([(3, .cols .cell .cell)], []),
  ([(3, .cols .cell (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) .cell) .cell)), (4, .cols .cell .cell)], [(5375603,
  1105299080, 2), (5391526, 1112230039, 3)]),
  ([(4, .cols .cell .cell)], []),
  ([(5, .cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell)], []),
  ([(2, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([(4, .cols (.cols .cell .cell) .cell)], []),
  ([(2, .cols .cell .cell), (4, .cols .cell .cell), (5, .cols .cell (.cols .cell .cell))], []),
  ([(4, .cols .cell .cell)], []),
  ([(4, .cols (.cols .cell .cell) .cell)], [(7095854, 1106436825, 2)]),
  ([(4, .cols .cell .cell)], []),
  ([], []),
  ([(4, .cols .cell .cell)], [(8087449, 1101754510, 0)]),
  ([], [])]

theorem lane10_9Sweep : slices ⟨90, 153, 319, 170, 14, 13, 283, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 9 8 14 9 254207 5 1024 1024 10
  2048 [(5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8)] [(7, 1), (8, 3), (7, 1)] [4539573, 7669113] lane10_9Cuts 16 32 = true :=
  by decide +kernel

theorem lane10_9Table : hardAll true 74 (0) [4539573, 7669113] = true :=
  by decide +kernel

theorem lane10_9Codes0 : codesOn true 74 (0) 0 6 lane10_9Cuts = true :=
  by decide +kernel

theorem lane10_9Codes : codes true 74 (0) lane10_9Cuts = true :=
  codes_all (n := 6) lane10_9Codes0 (by decide +kernel)

def lane10_10Cuts : Marks := [([(2, .cols (.cols .cell .cell) .cell)], []),
  ([(2, .cols .cell .cell)], [(518877, 1095630678, 0)]),
  ([(2, .cols .cell .cell)], [(583816, 1099891651, 1), (691047, 1094910365, 0), (747566, 1100514985, 1)]),
  ([(2, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols .cell .cell)], []),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols .cell .cell)], []),
  ([(2, .cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell))], []),
  ([(2, .cols .cell .cell)], [(1870604, 1095370428, 0)]),
  ([], [(2164933, 1099513701, 1), (2173689, 1095473753, 0)]),
  ([(2, .cols .cell .cell)], [(2509185, 1098161994, 1)]),
  ([(2, .cols .cell .cell)], [(2804001, 1099002515, 1)]),
  ([(2, .cols .cell .cell)], [(3017686, 1094420941, 0)]),
  ([(2, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell)], []),
  ([(1, .cols .cell .cell), (2, .cols (.cols .cell .cell) .cell)], [(3795258, 1098841744, 1), (3828429, 1095723360, 0)]),
  ([(1, .cols .cell .cell)], [(4016397, 1099108101, 1)])]

theorem lane10_10Sweep : slices ⟨90, 153, 319, 170, 16, 13, 283, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 9 0) 9 9 16 9 254463 5 1024 2048
  10 3072 [(5, 5), (5, 6), (5, 7), (5, 8), (5, 9)] [(9, 2)] [3221592] lane10_10Cuts 0 16 = true :=
  by decide +kernel

theorem lane10_10Table : hardAll true 74 (0) [3221592] = true :=
  by decide +kernel

theorem lane10_10Codes0 : codesOn true 74 (0) 0 13 lane10_10Cuts = true :=
  by decide +kernel

theorem lane10_10Codes : codes true 74 (0) lane10_10Cuts = true :=
  codes_all (n := 13) lane10_10Codes0 (by decide +kernel)

end AsIf.Trigamma
