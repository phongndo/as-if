import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 124, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane16_6Cuts : Marks := [([], [(294050, 1099944232, 3)]),
  ([], []),
  ([], [(1186213, 1098782381, 2), (1207721, 1096629376, 1)]),
  ([], [(2051107, 1099543849, 3)]),
  ([], []),
  ([(1, .cols (.cols .cell .cell) .cell)], [(2779685, 1098782384, 2)]),
  ([(3, .cols .cell .cell)], [(3172896, 1100868064, 3)]),
  ([], [])]

theorem lane16_6Sweep : slices ⟨90, 198, 373, 197, 13, 7, 328, byLoss 113⟩ (poles 90 13) (bulk 90 13 10) (slow 90 11 0) 10 2 13 10 524163 12 65536 32
  4 48 [(12, 0), (12, 1), (12, 2)] [(2, 4)] [] lane16_6Cuts 0 8 = true :=
  by decide +kernel

theorem lane16_6Table : hardAll true 80 (0) [] = true :=
  by decide +kernel

theorem lane16_6Codes0 : codesOn true 80 (0) 0 6 lane16_6Cuts = true :=
  by decide +kernel

theorem lane16_6Codes : codes true 80 (0) lane16_6Cuts = true :=
  codes_all (n := 6) lane16_6Codes0 (by decide +kernel)

def lane16_7Cuts : Marks := [([], []),
  ([], [(5041069, 1095101576, 0), (5051561, 1096629380, 1)]),
  ([], [(5360551, 1097612670, 2)]),
  ([], []),
  ([(1, .cols .cell .cell)], [(6766243, 1099543850, 3)]),
  ([], []),
  ([(3, .cols (.cols .cell .cell) .cell)], []),
  ([(3, .cols (.cols .cell .cell) .cell)], [])]

theorem lane16_7Sweep : slices ⟨90, 198, 373, 197, 13, 7, 328, byLoss 113⟩ (poles 90 13) (bulk 90 13 10) (slow 90 11 0) 10 2 13 10 524163 12 65536 32
  4 48 [(12, 0), (12, 1), (12, 2)] [(2, 4)] [] lane16_7Cuts 8 16 = true :=
  by decide +kernel

theorem lane16_7Table : hardAll true 80 (0) [] = true :=
  by decide +kernel

theorem lane16_7Codes0 : codesOn true 80 (0) 0 4 lane16_7Cuts = true :=
  by decide +kernel

theorem lane16_7Codes : codes true 80 (0) lane16_7Cuts = true :=
  codes_all (n := 4) lane16_7Codes0 (by decide +kernel)

end AsIf.Trigamma
