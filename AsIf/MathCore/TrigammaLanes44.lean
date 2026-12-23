import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 44, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane6_19Cuts : Marks := [([], [(4417961, 1098408079, 1)]),
  ([], []),
  ([], []),
  ([], [(5074089, 1098878292, 1)]),
  ([(1, .cols (.cols (.cols .cell .cell) .cell) .cell)], []),
  ([], []),
  ([], [(5986724, 1096360614, 2)]),
  ([(2, .cols .cell .cell)], [(6116582, 1095877384, 2)]),
  ([], [(6383449, 1098068072, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7425214, 1095152873, 3)]),
  ([], []),
  ([], []),
  ([], [])]

theorem lane6_19Sweep : slices ⟨90, 169, 319, 170, 13, 17, 299, byLoss 113⟩ (poles 90 13) (bulk 90 13 10) (slow 90 9 0) 9 12 13 9 135167 1 64 81920 14
  98304 [(1, 9), (1, 10), (1, 11), (1, 12)] [(12, 4)] [] lane6_19Cuts 16 32 = true :=
  by decide +kernel

theorem lane6_19Table : hardAll true 70 (0) [] = true :=
  by decide +kernel

theorem lane6_19Codes0 : codesOn true 70 (0) 0 6 lane6_19Cuts = true :=
  by decide +kernel

theorem lane6_19Codes : codes true 70 (0) lane6_19Cuts = true :=
  codes_all (n := 6) lane6_19Codes0 (by decide +kernel)

def lane6_20Cuts : Marks := [([(1, .cols .cell .cell), (2, .cols .cell (.cols .cell .cell))], [(233946, 1103733747, 2), (244132, 1113680726, 0)]),
  ([(1, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([(2, .cols .cell (.cols .cell .cell)), (4, .cols .cell .cell)], []),
  ([], [])]

theorem lane6_20Sweep : slices ⟨90, 198, 411, 216, 16, 17, 328, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 11 0) 11 12 16 11 397311 2 64 98304
  14 114688 [(2, 10), (2, 11), (2, 12)] [(12, 4)] [] lane6_20Cuts 0 4 = true :=
  by decide +kernel

theorem lane6_20Table : hardAll true 70 (0) [] = true :=
  by decide +kernel

theorem lane6_20Codes0 : codesOn true 70 (0) 0 2 lane6_20Cuts = true :=
  by decide +kernel

theorem lane6_20Codes : codes true 70 (0) lane6_20Cuts = true :=
  codes_all (n := 2) lane6_20Codes0 (by decide +kernel)

def lane6_21Cuts : Marks := [([(1, .cols .cell .cell)], [(2590706, 1101977972, 3)]),
  ([(2, .cols (.cols .cell (.cols .cell .cell)) .cell), (3, .cols .cell .cell)], [(2722653, 1102532628, 3)]),
  ([(1, .cols .cell (.cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))) .cell)), (4, .cols .cell .cell)], []),
  ([(1, .cols .cell .cell), (2, .cols (.cols .cell (.cols .cell .cell)) .cell), (4, .cols .cell .cell)], [(4031187, 1101234047, 3)])]

theorem lane6_21Sweep : slices ⟨90, 198, 411, 216, 16, 17, 328, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 11 0) 11 12 16 11 397311 2 64 98304
  14 114688 [(2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12)] [(12, 4)] [] lane6_21Cuts 4 8 = true :=
  by decide +kernel

theorem lane6_21Table : hardAll true 70 (0) [] = true :=
  by decide +kernel

theorem lane6_21Codes0 : codesOn true 70 (0) 0 3 lane6_21Cuts = true :=
  by decide +kernel

theorem lane6_21Codes : codes true 70 (0) lane6_21Cuts = true :=
  codes_all (n := 3) lane6_21Codes0 (by decide +kernel)

end AsIf.Trigamma
