import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 119, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane15_12Cuts : Marks := [([], []),
  ([], [(944306, 1097612652, 1)]),
  ([(1, .cols (.cols .cell .cell) .cell)], [(1560489, 1095614505, 2)]),
  ([], []),
  ([(2, .cols .cell .cell)], []),
  ([], []),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([(2, .cols .cell .cell)], [(3888811, 1095994758, 2), (4185005, 1096408763, 2)])]

theorem lane15_12Sweep : slices ⟨90, 198, 373, 197, 13, 8, 328, byLoss 113⟩ (poles 90 13) (bulk 90 13 10) (slow 90 11 0) 10 3 13 10 524039 11 32768
  160 5 192 [(11, 1), (11, 2), (11, 3)] [(3, 4)] [] lane15_12Cuts 0 8 = true :=
  by decide +kernel

theorem lane15_12Table : hardAll true 79 (0) [] = true :=
  by decide +kernel

theorem lane15_12Codes0 : codesOn true 79 (0) 0 4 lane15_12Cuts = true :=
  by decide +kernel

theorem lane15_12Codes : codes true 79 (0) lane15_12Cuts = true :=
  codes_all (n := 4) lane15_12Codes0 (by decide +kernel)

def lane15_13Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane15_13Sweep : slices ⟨90, 198, 373, 197, 13, 8, 328, byLoss 113⟩ (poles 90 13) (bulk 90 13 10) (slow 90 11 0) 10 3 13 10 524039 11 32768
  160 5 192 [(11, 1), (11, 2), (11, 3)] [(3, 4)] [] lane15_13Cuts 8 16 = true :=
  by decide +kernel

theorem lane15_13Table : hardAll true 79 (0) [] = true :=
  by decide +kernel

theorem lane15_13Codes0 : codesOn true 79 (0) 0 0 lane15_13Cuts = true :=
  by decide +kernel

theorem lane15_13Codes : codes true 79 (0) lane15_13Cuts = true :=
  codes_all (n := 0) lane15_13Codes0 (by decide +kernel)

end AsIf.Trigamma
