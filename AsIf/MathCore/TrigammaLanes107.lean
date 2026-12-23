import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 107, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane14_5Cuts : Marks := [([(4, .cols .cell .cell)], [(4389441, 1115874015, 3)]),
  ([], []),
  ([(4, .cols (.cols .cell .cell) .cell)], []),
  ([(2, .cols (.cols .cell .cell) .cell), (4, .cols .cell .cell)], []),
  ([(4, .cols .cell (.cols .cell .cell))], []),
  ([(4, .cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell)], []),
  ([(3, .cols .cell (.cols .cell .cell)), (4, .cols .cell .cell)], [(5898869, 1102477421, 0)]),
  ([(3, .cols .cell .cell), (4, .cols .cell .cell)], [(6214744, 1108696673, 2)]),
  ([(3, .cols .cell .cell), (4, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(6433858, 1115574921, 3)]),
  ([], []),
  ([(3, .cols .cell (.cols .cell .cell)), (4, .cols .cell .cell)], [(6869596, 1107946963, 2)]),
  ([(3, .cols .cell .cell), (4, .cols (.cols (.cols .cell .cell) .cell) .cell)], []),
  ([], []),
  ([], [(7819875, 1106401969, 1)]),
  ([(2, .cols .cell .cell)], []),
  ([], [])]

theorem lane14_5Sweep : slices ⟨90, 153, 283, 152, 16, 9, 283, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 9 0) 8 4 16 8 261647 9 16384 64 6
  128 [(9, 0), (9, 1), (9, 2), (9, 3), (9, 4)] [(4, 4)] [] lane14_5Cuts 16 32 = true :=
  by decide +kernel

theorem lane14_5Table : hardAll true 78 (0) [] = true :=
  by decide +kernel

theorem lane14_5Codes0 : codesOn true 78 (0) 0 6 lane14_5Cuts = true :=
  by decide +kernel

theorem lane14_5Codes : codes true 78 (0) lane14_5Cuts = true :=
  codes_all (n := 6) lane14_5Codes0 (by decide +kernel)

def lane14_6Cuts : Marks := [([(3, .cols (.cols .cell .cell) .cell), (4, .cols .cell .cell)], [(409748, 1098782335, 2)]),
  ([(3, .cols .cell (.cols .cell .cell)), (4, .cols .cell .cell)], [(797346, 1096859559, 1)]),
  ([(4, .cols .cell .cell)], []),
  ([(3, .cols .cell (.cols .cell .cell)), (4, .cols .cell .cell)], [(1805450, 1099739373, 3)]),
  ([(3, .cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell)], [(2207882, 1099739375, 3), (2285725, 1097480259, 2), (2354344, 1096197329, 1),
  (2563732, 1098782346, 2)]),
  ([], []),
  ([], []),
  ([(2, .cols .cell .cell)], [(3822747, 1097747908, 2), (4098228, 1095101543, 0)])]

theorem lane14_6Sweep : slices ⟨90, 198, 373, 197, 13, 9, 328, byLoss 113⟩ (poles 90 13) (bulk 90 13 10) (slow 90 11 0) 10 4 13 10 523791 10 16384 128
  6 192 [(10, 0), (10, 1), (10, 2), (10, 3), (10, 4)] [(4, 4)] [] lane14_6Cuts 0 8 = true :=
  by decide +kernel

theorem lane14_6Table : hardAll true 78 (0) [] = true :=
  by decide +kernel

theorem lane14_6Codes0 : codesOn true 78 (0) 0 9 lane14_6Cuts = true :=
  by decide +kernel

theorem lane14_6Codes : codes true 78 (0) lane14_6Cuts = true :=
  codes_all (n := 9) lane14_6Codes0 (by decide +kernel)

end AsIf.Trigamma
