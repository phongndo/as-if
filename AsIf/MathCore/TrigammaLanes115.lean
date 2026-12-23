import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 115, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane15_4Cuts : Marks := [([(3, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([(4, .cols (.cols .cell .cell) .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([(3, .cols .cell .cell), (4, .cols (.cols .cell .cell) .cell)], [(890431, 1101128423, 0)]),
  ([(2, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], [(1463584, 1116129702, 3), (1485614, 1107946965, 2)]),
  ([(4, .cols .cell .cell)], []),
  ([(3, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([(3, .cols .cell .cell)], [(2232102, 1111706321, 3)]),
  ([(3, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([(2, .cols (.cols .cell .cell) .cell), (3, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([], []),
  ([(2, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([], [])]

theorem lane15_4Sweep : slices ⟨90, 153, 283, 152, 16, 8, 283, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 9 0) 8 3 16 8 261895 10 32768 32 5
  64 [(10, 1), (10, 2), (10, 3)] [(3, 4)] [] lane15_4Cuts 0 16 = true :=
  by decide +kernel

theorem lane15_4Table : hardAll true 79 (0) [] = true :=
  by decide +kernel

theorem lane15_4Codes0 : codesOn true 79 (0) 0 4 lane15_4Cuts = true :=
  by decide +kernel

theorem lane15_4Codes : codes true 79 (0) lane15_4Cuts = true :=
  codes_all (n := 4) lane15_4Codes0 (by decide +kernel)

def lane15_5Cuts : Marks := [([(3, .cols .cell .cell), (4, .cols .cell .cell)], [(4234535, 1111106170, 3)]),
  ([(3, .cols .cell .cell), (4, .cols (.cols .cell .cell) .cell)], []),
  ([(2, .cols .cell .cell)], [(4728361, 1110035575, 2), (4887329, 1115574924, 3)]),
  ([(4, .cols .cell .cell)], []),
  ([(3, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([(1, .cols .cell .cell), (2, .cols .cell (.cols .cell .cell)), (3, .cols .cell .cell), (4, .cols .cell .cell)], [(5603118, 1107946968, 2)]),
  ([(3, .cols .cell .cell)], [(5792575, 1101128429, 0)]),
  ([(2, .cols .cell .cell), (3, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell), (3, .cols .cell .cell), (4, .cols (.cols .cell .cell) .cell)], []),
  ([(3, .cols .cell .cell), (4, .cols .cell .cell)], [(6685219, 1113827222, 3)]),
  ([(3, .cols .cell .cell)], [(6913066, 1109557046, 2), (6934577, 1106686740, 1)]),
  ([(4, .cols .cell .cell)], [(7159079, 1111106170, 3)]),
  ([], [(7366437, 1112356032, 3)]),
  ([(3, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], [(7995944, 1110550688, 2)]),
  ([(2, .cols .cell .cell)], [])]

theorem lane15_5Sweep : slices ⟨90, 153, 283, 152, 16, 8, 283, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 9 0) 8 3 16 8 261895 10 32768 32 5
  64 [(10, 1), (10, 2), (10, 3)] [(3, 4)] [] lane15_5Cuts 16 32 = true :=
  by decide +kernel

theorem lane15_5Table : hardAll true 79 (0) [] = true :=
  by decide +kernel

theorem lane15_5Codes0 : codesOn true 79 (0) 0 11 lane15_5Cuts = true :=
  by decide +kernel

theorem lane15_5Codes : codes true 79 (0) lane15_5Cuts = true :=
  codes_all (n := 11) lane15_5Codes0 (by decide +kernel)

end AsIf.Trigamma
