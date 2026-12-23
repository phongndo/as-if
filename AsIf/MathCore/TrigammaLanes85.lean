import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 85, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane11_14Cuts : Marks := [([], []),
  ([(1, .cols .cell (.cols (.cols .cell .cell) .cell))], []),
  ([(5, .cols .cell .cell)], [(757089, 1109585835, 2)]),
  ([(5, .cols .cell .cell)], [(1039480, 1103186542, 4)]),
  ([], []),
  ([(5, .cols .cell .cell)], []),
  ([(3, .cols .cell (.cols .cell .cell))], []),
  ([], [(2006037, 1101212279, 4)]),
  ([(3, .cols (.cols .cell (.cols .cell .cell)) .cell)], [(2317402, 1102519387, 4)]),
  ([], [(2489459, 1103070642, 4)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(5, .cols (.cols (.cols .cell .cell) .cell) .cell)], []),
  ([(3, .cols .cell .cell)], [])]

theorem lane11_14Sweep : slices ⟨90, 153, 319, 170, 14, 12, 283, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 9 7 14 9 258175 6 2048 3072 9
  3584 [(6, 3), (6, 4), (6, 5), (6, 6), (6, 7)] [(7, 3), (6, 2)] [] lane11_14Cuts 0 16 = true :=
  by decide +kernel

theorem lane11_14Table : hardAll true 75 (0) [] = true :=
  by decide +kernel

theorem lane11_14Codes0 : codesOn true 75 (0) 0 5 lane11_14Cuts = true :=
  by decide +kernel

theorem lane11_14Codes : codes true 75 (0) lane11_14Cuts = true :=
  codes_all (n := 5) lane11_14Codes0 (by decide +kernel)

def lane11_15Cuts : Marks := [([(1, .cols .cell (.cols .cell .cell))], []),
  ([(3, .cols .cell .cell)], []),
  ([(5, .cols .cell .cell)], []),
  ([], []),
  ([], [(5418108, 1103280792, 4), (5430762, 1115223012, 0)]),
  ([(3, .cols .cell (.cols .cell (.cols .cell .cell)))], [(5721405, 1108621929, 2)]),
  ([], [(5782594, 1102031497, 4)]),
  ([(5, .cols .cell .cell)], []),
  ([], []),
  ([], [(6593810, 1107648963, 2)]),
  ([(5, .cols .cell .cell)], [(6831599, 1115515385, 0)]),
  ([], []),
  ([(3, .cols (.cols .cell .cell) .cell), (5, .cols .cell .cell)], []),
  ([(1, .cols .cell (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)))], []),
  ([], []),
  ([], [(8141864, 1101544007, 4)])]

theorem lane11_15Sweep : slices ⟨90, 153, 319, 170, 14, 12, 283, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 9 7 14 9 258175 6 2048 3072 9
  3584 [(6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7)] [(7, 3), (6, 2)] [] lane11_15Cuts 16 32 = true :=
  by decide +kernel

theorem lane11_15Table : hardAll true 75 (0) [] = true :=
  by decide +kernel

theorem lane11_15Codes0 : codesOn true 75 (0) 0 7 lane11_15Cuts = true :=
  by decide +kernel

theorem lane11_15Codes : codes true 75 (0) lane11_15Cuts = true :=
  codes_all (n := 7) lane11_15Codes0 (by decide +kernel)

end AsIf.Trigamma
