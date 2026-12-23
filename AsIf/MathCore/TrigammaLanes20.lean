import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 20, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane3_10Cuts : Marks := [([], [(693285, 1095547631, 5), (773650, 1100075786, 0)]),
  ([(3, .cols .cell .cell)], []),
  ([], [(2756933, 1094297225, 7), (2785208, 1095339207, 6), (2844706, 1098852914, 2)]),
  ([(2, .cols .cell .cell)], [(3890613, 1098651003, 2)])]

theorem lane3_10Sweep : slices ⟨90, 247, 283, 152, 10, 20, 377, byLoss 113⟩ (poles 90 10) (bulk 90 13 10) (slow 90 13 2) 5 14 10 5 16383 0 8 655360 17
  786432 [(0, 13), (0, 14)] [(14, 8)] [] lane3_10Cuts 0 4 = true :=
  by decide +kernel

theorem lane3_10Table : hardAll true 67 (0) [] = true :=
  by decide +kernel

theorem lane3_10Codes0 : codesOn true 67 (0) 0 6 lane3_10Cuts = true :=
  by decide +kernel

theorem lane3_10Codes : codes true 67 (0) lane3_10Cuts = true :=
  codes_all (n := 6) lane3_10Codes0 (by decide +kernel)

def lane3_11Cuts : Marks := [([], [(4866317, 1094724407, 6)]),
  ([(2, .cols (.cols .cell .cell) .cell)], [(5954339, 1096487413, 4)]),
  ([(2, .cols .cell .cell)], [(6965023, 1094791336, 6), (6983363, 1095531315, 5)]),
  ([(2, .cols (.cols .cell .cell) .cell)], [(8003917, 1094458918, 7)])]

theorem lane3_11Sweep : slices ⟨90, 247, 283, 152, 10, 20, 377, byLoss 113⟩ (poles 90 10) (bulk 90 13 10) (slow 90 13 2) 5 14 10 5 16383 0 8 655360 17
  786432 [(0, 12), (0, 13), (0, 14)] [(14, 8)] [] lane3_11Cuts 4 8 = true :=
  by decide +kernel

theorem lane3_11Table : hardAll true 67 (0) [] = true :=
  by decide +kernel

theorem lane3_11Codes0 : codesOn true 67 (0) 0 5 lane3_11Cuts = true :=
  by decide +kernel

theorem lane3_11Codes : codes true 67 (0) lane3_11Cuts = true :=
  codes_all (n := 5) lane3_11Codes0 (by decide +kernel)

def lane3_12Cuts : Marks := [([(4, .cols .cell (.cols .cell .cell)), (6, .cols .cell .cell)], [(805616, 1102152380, 5), (834404, 1104906786, 4)]),
  ([(1, .cols .cell (.cols .cell .cell)), (3, .cols .cell .cell)], []),
  ([(3, .cols .cell .cell), (4, .cols .cell (.cols .cell .cell))], [(2986085, 1111097331, 1)]),
  ([(3, .cols .cell .cell), (6, .cols .cell .cell)], [])]

theorem lane3_12Sweep : slices ⟨90, 247, 391, 206, 13, 20, 377, byLoss 113⟩ (poles 90 13) (bulk 90 13 10) (slow 90 13 2) 6 15 13 6 32767 0 8 786432 17
  917504 [(0, 12), (0, 13), (0, 14), (0, 15)] [(15, 2), (14, 4)] [] lane3_12Cuts 0 4 = true :=
  by decide +kernel

theorem lane3_12Table : hardAll true 67 (0) [] = true :=
  by decide +kernel

theorem lane3_12Codes0 : codesOn true 67 (0) 0 3 lane3_12Cuts = true :=
  by decide +kernel

theorem lane3_12Codes : codes true 67 (0) lane3_12Cuts = true :=
  codes_all (n := 3) lane3_12Codes0 (by decide +kernel)

end AsIf.Trigamma
