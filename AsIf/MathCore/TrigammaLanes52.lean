import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 52, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane7_17Cuts : Marks := [([], [(4367827, 1095068149, 2)]),
  ([], []),
  ([], [(4762986, 1096493777, 2), (4832403, 1100063679, 0)]),
  ([], []),
  ([], [(5416059, 1094860903, 2)]),
  ([], [(5549106, 1096233046, 2)]),
  ([(2, .cols .cell (.cols .cell (.cols (.cols (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))) .cell) .cell)))], [(5944800, 1098737853,
  1)]),
  ([], []),
  ([(1, .cols .cell .cell)], []),
  ([], []),
  ([], [(6990633, 1096022193, 2)]),
  ([], [(7251730, 1095272711, 2)]),
  ([], []),
  ([(1, .cols .cell .cell)], []),
  ([], [(7971836, 1094788008, 2)]),
  ([], [])]

theorem lane7_17Sweep : slices ⟨90, 156, 343, 182, 14, 16, 286, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 9 12 14 9 200703 2 128 40960
  13 49152 [(2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12)] [(12, 1), (11, 2)] [] lane7_17Cuts 16 32 = true :=
  by decide +kernel

theorem lane7_17Table : hardAll true 71 (0) [] = true :=
  by decide +kernel

theorem lane7_17Codes0 : codesOn true 71 (0) 0 9 lane7_17Cuts = true :=
  by decide +kernel

theorem lane7_17Codes : codes true 71 (0) lane7_17Cuts = true :=
  codes_all (n := 9) lane7_17Codes0 (by decide +kernel)

def lane7_18Cuts : Marks := [([], [(253042, 1113392152, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell) .cell)))], []),
  ([(4, .cols .cell .cell)], [(579906, 1111254535, 1)]),
  ([], [(970398, 1106464282, 3)]),
  ([], []),
  ([(3, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([], []),
  ([], []),
  ([(3, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([(5, .cols .cell .cell)], []),
  ([], []),
  ([(5, .cols .cell .cell)], []),
  ([], []),
  ([], [(3785963, 1102281998, 4), (3921706, 1110116095, 2)]),
  ([(5, .cols .cell .cell)], [])]

theorem lane7_18Sweep : slices ⟨90, 156, 319, 170, 14, 16, 286, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 9 11 14 9 198655 2 128 49152
  13 57344 [(2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11)] [(11, 3), (10, 2)] [] lane7_18Cuts 0 16 = true :=
  by decide +kernel

theorem lane7_18Table : hardAll true 71 (0) [] = true :=
  by decide +kernel

theorem lane7_18Codes0 : codesOn true 71 (0) 0 5 lane7_18Cuts = true :=
  by decide +kernel

theorem lane7_18Codes : codes true 71 (0) lane7_18Cuts = true :=
  codes_all (n := 5) lane7_18Codes0 (by decide +kernel)

end AsIf.Trigamma
