import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 68, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane9_17Cuts : Marks := [([], []),
  ([(1, .cols (.cols .cell .cell) .cell)], [(4631767, 1097986118, 0)]),
  ([(1, .cols .cell (.cols (.cols .cell .cell) .cell))], []),
  ([], []),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([], []),
  ([], [(6090264, 1099244036, 0), (6286222, 1096677745, 1)]),
  ([], []),
  ([(1, .cols .cell .cell)], [(6728610, 1096749336, 1)]),
  ([], [(6842377, 1094271337, 1), (7007832, 1099425575, 0)]),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([(1, .cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell))], []),
  ([], []),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([(1, .cols .cell (.cols .cell .cell))], [])]

theorem lane9_17Sweep : slices ⟨90, 153, 331, 176, 16, 14, 283, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 9 0) 9 10 16 9 246783 4 512 10240
  11 12288 [(4, 6), (4, 7), (4, 8), (4, 9), (4, 10)] [(10, 2)] [] lane9_17Cuts 16 32 = true :=
  by decide +kernel

theorem lane9_17Table : hardAll true 73 (0) [] = true :=
  by decide +kernel

theorem lane9_17Codes0 : codesOn true 73 (0) 0 6 lane9_17Cuts = true :=
  by decide +kernel

theorem lane9_17Codes : codes true 73 (0) lane9_17Cuts = true :=
  codes_all (n := 6) lane9_17Codes0 (by decide +kernel)

def lane9_18Cuts : Marks := [([(4, .cols .cell (.cols .cell .cell))], [(96120, 1114553477, 0), (160006, 1102020879, 4)]),
  ([], [(275635, 1108233168, 2)]),
  ([], []),
  ([(3, .cols .cell (.cols .cell .cell))], []),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([], [(1650859, 1101592952, 4)]),
  ([(3, .cols .cell (.cols .cell .cell))], []),
  ([(5, .cols .cell .cell)], [(2111405, 1115295000, 0)]),
  ([], []),
  ([(5, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], [(3503932, 1113777034, 0)]),
  ([(3, .cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell) .cell)], [(3831291, 1110508695, 2)]),
  ([], [])]

theorem lane9_18Sweep : slices ⟨90, 153, 319, 170, 14, 14, 283, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 9 9 14 9 246271 4 512 12288 11
  14336 [(4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9)] [(9, 3), (8, 2)] [] lane9_18Cuts 0 16 = true :=
  by decide +kernel

theorem lane9_18Table : hardAll true 73 (0) [] = true :=
  by decide +kernel

theorem lane9_18Codes0 : codesOn true 73 (0) 0 7 lane9_18Cuts = true :=
  by decide +kernel

theorem lane9_18Codes : codes true 73 (0) lane9_18Cuts = true :=
  codes_all (n := 7) lane9_18Codes0 (by decide +kernel)

end AsIf.Trigamma
