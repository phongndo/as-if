import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 128, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane16_14Cuts : Marks := [([(1, .cols .cell .cell)], [(257128, 1107283576, 1)]),
  ([(1, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1535720, 1107283577, 1)]),
  ([(1, .cols .cell .cell)], [(1722349, 1111706324, 0)]),
  ([], []),
  ([], []),
  ([], [(2421222, 1105100979, 2), (2449900, 1110550688, 0)]),
  ([], [(2706529, 1101402070, 3)]),
  ([(1, .cols .cell .cell)], []),
  ([], [(3258088, 1107283577, 1)]),
  ([], [(3569253, 1104189787, 2), (3610985, 1107946969, 1)]),
  ([], []),
  ([], [(4166895, 1114662421, 0)])]

theorem lane16_14Sweep : slices ⟨90, 153, 283, 152, 16, 7, 283, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 9 0) 8 2 16 8 262019 11 65536 96 4
  112 [(11, 1), (11, 2)] [(2, 4)] [] lane16_14Cuts 0 16 = true :=
  by decide +kernel

theorem lane16_14Table : hardAll true 80 (0) [] = true :=
  by decide +kernel

theorem lane16_14Codes0 : codesOn true 80 (0) 0 10 lane16_14Cuts = true :=
  by decide +kernel

theorem lane16_14Codes : codes true 80 (0) lane16_14Cuts = true :=
  codes_all (n := 10) lane16_14Codes0 (by decide +kernel)

def lane16_15Cuts : Marks := [([(2, .cols (.cols .cell .cell) .cell)], [(4256995, 1102647711, 3)]),
  ([(1, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([(1, .cols .cell .cell)], []),
  ([], []),
  ([], [(5897838, 1113060873, 0)]),
  ([(2, .cols (.cols .cell .cell) .cell)], [(6083181, 1111706325, 0)]),
  ([], []),
  ([], []),
  ([(1, .cols .cell .cell)], []),
  ([], [(7193187, 1102647713, 3)]),
  ([(1, .cols .cell .cell)], [(7558886, 1105100981, 2)]),
  ([(1, .cols .cell .cell)], []),
  ([(2, .cols (.cols .cell .cell) .cell)], []),
  ([], [])]

theorem lane16_15Sweep : slices ⟨90, 153, 283, 152, 16, 7, 283, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 9 0) 8 2 16 8 262019 11 65536 96 4
  112 [(11, 0), (11, 1), (11, 2)] [(2, 4)] [] lane16_15Cuts 16 32 = true :=
  by decide +kernel

theorem lane16_15Table : hardAll true 80 (0) [] = true :=
  by decide +kernel

theorem lane16_15Codes0 : codesOn true 80 (0) 0 5 lane16_15Cuts = true :=
  by decide +kernel

theorem lane16_15Codes : codes true 80 (0) lane16_15Cuts = true :=
  codes_all (n := 5) lane16_15Codes0 (by decide +kernel)

def lane16_16Cuts : Marks := [([], [(669042, 1118694390, 13)]),
  ([], [])]

theorem lane16_16Sweep : slices ⟨90, 266, 471, 246, 12, 7, 396, byLoss 113⟩ (poles 90 7) (bulk 90 14 10) (slow 90 14 0) 12 0 7 12 1048448 13 65536 112
  4 128 [(13, 0)] [(0, 16)] [] lane16_16Cuts 0 2 = true :=
  by decide +kernel

theorem lane16_16Table : hardAll true 80 (0) [] = true :=
  by decide +kernel

theorem lane16_16Codes0 : codesOn true 80 (0) 0 1 lane16_16Cuts = true :=
  by decide +kernel

theorem lane16_16Codes : codes true 80 (0) lane16_16Cuts = true :=
  codes_all (n := 1) lane16_16Codes0 (by decide +kernel)

end AsIf.Trigamma
