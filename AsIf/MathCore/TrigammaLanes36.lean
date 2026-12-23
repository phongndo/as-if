import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 36, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane5_17Cuts : Marks := [([], []),
  ([], [(4642365, 1098622400, 1)]),
  ([], [(4890126, 1095331688, 2), (4901864, 1097859169, 1)]),
  ([], []),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([], [(5947673, 1097148685, 1)]),
  ([], []),
  ([(1, .cols (.cols .cell .cell) .cell)], [(6458121, 1094598512, 2)]),
  ([], [(6720252, 1094597059, 2), (6728995, 1096033456, 2)]),
  ([], []),
  ([], [(7263141, 1098425932, 1)]),
  ([(2, .cols .cell .cell)], []),
  ([], []),
  ([], [(8045683, 1097363028, 1)]),
  ([], [])]

theorem lane5_17Sweep : slices ⟨90, 182, 395, 208, 14, 18, 312, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 5 14 14 5 16383 0 32 163840 15
  196608 [(0, 11), (0, 12), (0, 13), (0, 14)] [(14, 1), (13, 2)] [] lane5_17Cuts 16 32 = true :=
  by decide +kernel

theorem lane5_17Table : hardAll true 69 (0) [] = true :=
  by decide +kernel

theorem lane5_17Codes0 : codesOn true 69 (0) 0 9 lane5_17Cuts = true :=
  by decide +kernel

theorem lane5_17Codes : codes true 69 (0) lane5_17Cuts = true :=
  codes_all (n := 9) lane5_17Codes0 (by decide +kernel)

def lane5_18Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1269426, 1110371415, 2)]),
  ([], []),
  ([(1, .cols .cell .cell), (3, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell), (5, .cols .cell .cell)], []),
  ([], [(2063640, 1115758766, 0)]),
  ([], [(2314133, 1108648604, 2)]),
  ([(3, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([(5, .cols .cell .cell)], []),
  ([(3, .cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell) (.cols .cell .cell))], []),
  ([], []),
  ([(2, .cols .cell .cell), (5, .cols .cell .cell)], [(3877567, 1104479721, 3)]),
  ([], [])]

theorem lane5_18Sweep : slices ⟨90, 182, 369, 195, 14, 18, 312, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 5 13 14 5 8191 0 32 196608 15
  229376 [(0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13)] [(13, 3), (12, 2)] [3624909] lane5_18Cuts 0 16 = true :=
  by decide +kernel

theorem lane5_18Table : hardAll true 69 (0) [3624909] = true :=
  by decide +kernel

theorem lane5_18Codes0 : codesOn true 69 (0) 0 4 lane5_18Cuts = true :=
  by decide +kernel

theorem lane5_18Codes : codes true 69 (0) lane5_18Cuts = true :=
  codes_all (n := 4) lane5_18Codes0 (by decide +kernel)

end AsIf.Trigamma
