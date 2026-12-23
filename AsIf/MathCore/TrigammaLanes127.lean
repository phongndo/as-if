import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 127, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane16_12Cuts : Marks := [([(1, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3048152, 1097099907, 1)]),
  ([], []),
  ([(1, .cols .cell .cell)], [(3828183, 1096629378, 2), (3842902, 1096197368, 2), (4078556, 1099178656, 0)])]

theorem lane16_12Sweep : slices ⟨90, 198, 373, 197, 13, 7, 328, byLoss 113⟩ (poles 90 13) (bulk 90 13 10) (slow 90 11 0) 10 2 13 10 524163 12 65536 80
  4 96 [(12, 0), (12, 1), (12, 2)] [(2, 4)] [] lane16_12Cuts 0 8 = true :=
  by decide +kernel

theorem lane16_12Table : hardAll true 80 (0) [] = true :=
  by decide +kernel

theorem lane16_12Codes0 : codesOn true 80 (0) 0 4 lane16_12Cuts = true :=
  by decide +kernel

theorem lane16_12Codes : codes true 80 (0) lane16_12Cuts = true :=
  codes_all (n := 4) lane16_12Codes0 (by decide +kernel)

def lane16_13Cuts : Marks := [([(1, .cols (.cols .cell .cell) .cell)], []),
  ([], [(5238229, 1095800605, 2)]),
  ([], []),
  ([(1, .cols (.cols .cell .cell) .cell)], [(5802206, 1099944234, 0)]),
  ([], []),
  ([], [(7052634, 1098171891, 1)]),
  ([], [(7437407, 1100384014, 0)]),
  ([], [])]

theorem lane16_13Sweep : slices ⟨90, 198, 373, 197, 13, 7, 328, byLoss 113⟩ (poles 90 13) (bulk 90 13 10) (slow 90 11 0) 10 2 13 10 524163 12 65536 80
  4 96 [(12, 0), (12, 1), (12, 2)] [(2, 4)] [] lane16_13Cuts 8 16 = true :=
  by decide +kernel

theorem lane16_13Table : hardAll true 80 (0) [] = true :=
  by decide +kernel

theorem lane16_13Codes0 : codesOn true 80 (0) 0 4 lane16_13Cuts = true :=
  by decide +kernel

theorem lane16_13Codes : codes true 80 (0) lane16_13Cuts = true :=
  codes_all (n := 4) lane16_13Codes0 (by decide +kernel)

end AsIf.Trigamma
