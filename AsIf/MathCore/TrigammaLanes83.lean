import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 83, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane11_9Cuts : Marks := [([], []),
  ([], [(4577003, 1092960688, 1)]),
  ([], [(4818732, 1092757655, 0)]),
  ([], [(5232345, 1093027582, 1)]),
  ([], [(5420816, 1092837900, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(1, .cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell)))], []),
  ([(2, .cols .cell .cell)], [(6891137, 1093426240, 1)]),
  ([], [(7079467, 1093942924, 1)]),
  ([], [(7526283, 1092562981, 0)]),
  ([], []),
  ([], []),
  ([], [(8386223, 1093202625, 1)])]

theorem lane11_9Sweep : slices ⟨90, 153, 319, 170, 13, 12, 283, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 9 0) 9 8 13 9 258303 6 2048 1536 9
  2048 [(6, 4), (6, 5), (6, 6), (6, 7), (6, 8)] [(8, 2)] [] lane11_9Cuts 16 32 = true :=
  by decide +kernel

theorem lane11_9Table : hardAll true 75 (0) [] = true :=
  by decide +kernel

theorem lane11_9Codes0 : codesOn true 75 (0) 0 8 lane11_9Cuts = true :=
  by decide +kernel

theorem lane11_9Codes : codes true 75 (0) lane11_9Cuts = true :=
  codes_all (n := 8) lane11_9Codes0 (by decide +kernel)

def lane11_10Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1804482, 1092711597, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(2623673, 1092690266, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3729715, 1093074798, 0), (3877361, 1094141572, 0)]),
  ([], [])]

theorem lane11_10Sweep : slices ⟨90, 153, 319, 170, 13, 12, 283, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 9 0) 9 8 13 9 258303 6 2048 2048 9
  2560 [(6, 8)] [(8, 2)] [] lane11_10Cuts 0 16 = true :=
  by decide +kernel

theorem lane11_10Table : hardAll true 75 (0) [] = true :=
  by decide +kernel

theorem lane11_10Codes0 : codesOn true 75 (0) 0 4 lane11_10Cuts = true :=
  by decide +kernel

theorem lane11_10Codes : codes true 75 (0) lane11_10Cuts = true :=
  codes_all (n := 4) lane11_10Codes0 (by decide +kernel)

def lane11_11Cuts : Marks := [([], []),
  ([(2, .cols .cell .cell)], [(4614366, 1092785073, 1)]),
  ([], [(4872570, 1093400199, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(6326389, 1092562960, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane11_11Sweep : slices ⟨90, 153, 319, 170, 13, 12, 283, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 9 0) 9 8 13 9 258303 6 2048 2048 9
  2560 [(6, 7), (6, 8)] [(8, 2)] [4626784] lane11_11Cuts 16 32 = true :=
  by decide +kernel

theorem lane11_11Table : hardAll true 75 (0) [4626784] = true :=
  by decide +kernel

theorem lane11_11Codes0 : codesOn true 75 (0) 0 3 lane11_11Cuts = true :=
  by decide +kernel

theorem lane11_11Codes : codes true 75 (0) lane11_11Cuts = true :=
  codes_all (n := 3) lane11_11Codes0 (by decide +kernel)

end AsIf.Trigamma
