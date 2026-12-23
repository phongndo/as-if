import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 42, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane6_13Cuts : Marks := [([(3, .cols .cell (.cols .cell .cell)), (4, .cols .cell .cell)], [(4240205, 1095147205, 0)]),
  ([(4, .cols .cell .cell)], [(4627648, 1097502628, 2)]),
  ([(3, .cols .cell (.cols .cell .cell)), (4, .cols .cell .cell)], []),
  ([], []),
  ([(3, .cols (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)) .cell)], [(5289646, 1094882945, 0), (5415854, 1096655694, 1)]),
  ([], []),
  ([(2, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell)], [(6071845, 1096383742, 1), (6200564, 1097477072, 2)]),
  ([], [(6329670, 1098572858, 2), (6464109, 1096800563, 1)]),
  ([], [(6727733, 1096166953, 1)]),
  ([(3, .cols .cell (.cols .cell .cell))], [(6985477, 1098307698, 2)]),
  ([(4, .cols .cell .cell)], []),
  ([], []),
  ([], [(7642537, 1097385941, 2)]),
  ([(2, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], [(8171808, 1095330916, 0), (8296984, 1097864903, 2)])]

theorem lane6_13Sweep : slices ⟨90, 169, 319, 170, 13, 17, 299, byLoss 113⟩ (poles 90 13) (bulk 90 13 10) (slow 90 9 0) 9 12 13 9 135167 1 64 32768 14
  49152 [(1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12)] [(12, 4)] [] lane6_13Cuts 16 32 = true :=
  by decide +kernel

theorem lane6_13Table : hardAll true 70 (0) [] = true :=
  by decide +kernel

theorem lane6_13Codes0 : codesOn true 70 (0) 0 13 lane6_13Cuts = true :=
  by decide +kernel

theorem lane6_13Codes : codes true 70 (0) lane6_13Cuts = true :=
  codes_all (n := 13) lane6_13Codes0 (by decide +kernel)

def lane6_14Cuts : Marks := [([(2, .cols (.cols .cell .cell) .cell)], []),
  ([], [(451545, 1092779087, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1495406, 1093358914, 1)]),
  ([], [(1624595, 1093687027, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3204130, 1092776255, 0), (3206799, 1092587116, 0)]),
  ([], []),
  ([], []),
  ([], [])]

theorem lane6_14Sweep : slices ⟨90, 156, 343, 182, 13, 17, 286, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 9 0) 9 13 13 9 139263 1 64 49152 14
  65536 [(1, 11), (1, 12), (1, 13)] [(13, 2)] [] lane6_14Cuts 0 16 = true :=
  by decide +kernel

theorem lane6_14Table : hardAll true 70 (0) [] = true :=
  by decide +kernel

theorem lane6_14Codes0 : codesOn true 70 (0) 0 5 lane6_14Cuts = true :=
  by decide +kernel

theorem lane6_14Codes : codes true 70 (0) lane6_14Cuts = true :=
  codes_all (n := 5) lane6_14Codes0 (by decide +kernel)

def lane6_15Cuts : Marks := [([(1, .cols .cell .cell)], []),
  ([(2, .cols (.cols .cell .cell) .cell)], [(4508046, 1093715559, 1), (4637120, 1094138819, 1), (4639395, 1093662917, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(5953383, 1093139642, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7259843, 1093860063, 1)]),
  ([], [(7527392, 1092996476, 1)]),
  ([], []),
  ([], []),
  ([], [(8176561, 1094028535, 1), (8184992, 1092768773, 0)])]

theorem lane6_15Sweep : slices ⟨90, 156, 343, 182, 13, 17, 286, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 9 0) 9 13 13 9 139263 1 64 49152 14
  65536 [(1, 11), (1, 12), (1, 13)] [(13, 2)] [] lane6_15Cuts 16 32 = true :=
  by decide +kernel

theorem lane6_15Table : hardAll true 70 (0) [] = true :=
  by decide +kernel

theorem lane6_15Codes0 : codesOn true 70 (0) 0 8 lane6_15Cuts = true :=
  by decide +kernel

theorem lane6_15Codes : codes true 70 (0) lane6_15Cuts = true :=
  codes_all (n := 8) lane6_15Codes0 (by decide +kernel)

end AsIf.Trigamma
