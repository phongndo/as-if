import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 34, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane5_12Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3788081, 1092712722, 0)]),
  ([], [(4031458, 1094116101, 1)])]

theorem lane5_12Sweep : slices ⟨90, 169, 367, 194, 13, 18, 299, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 9 0) 5 14 13 5 16383 0 32 98304 15
  131072 [(0, 12), (0, 13), (0, 14)] [(14, 2)] [906537] lane5_12Cuts 0 16 = true :=
  by decide +kernel

theorem lane5_12Table : hardAll true 69 (0) [906537] = true :=
  by decide +kernel

theorem lane5_12Codes0 : codesOn true 69 (0) 0 2 lane5_12Cuts = true :=
  by decide +kernel

theorem lane5_12Codes : codes true 69 (0) lane5_12Cuts = true :=
  codes_all (n := 2) lane5_12Codes0 (by decide +kernel)

def lane5_13Cuts : Marks := [([], []),
  ([], [(4568673, 1093004915, 1)]),
  ([], []),
  ([], [(5109187, 1092469512, 0)]),
  ([], []),
  ([], []),
  ([], [(5870238, 1093719252, 1)]),
  ([], []),
  ([], []),
  ([], [(6677996, 1092527905, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane5_13Sweep : slices ⟨90, 169, 367, 194, 13, 18, 299, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 9 0) 5 14 13 5 16383 0 32 98304 15
  131072 [(0, 14)] [(14, 2)] [6664520] lane5_13Cuts 16 32 = true :=
  by decide +kernel

theorem lane5_13Table : hardAll true 69 (0) [6664520] = true :=
  by decide +kernel

theorem lane5_13Codes0 : codesOn true 69 (0) 0 4 lane5_13Cuts = true :=
  by decide +kernel

theorem lane5_13Codes : codes true 69 (0) lane5_13Cuts = true :=
  codes_all (n := 4) lane5_13Codes0 (by decide +kernel)

def lane5_14Cuts : Marks := [([], []),
  ([], [(407716, 1092767578, 1)]),
  ([], [(683371, 1093709361, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(2777062, 1093405305, 0)]),
  ([(2, .cols .cell (.cols .cell (.cols .cell .cell)))], []),
  ([], []),
  ([], []),
  ([], [(3807083, 1092510767, 1)]),
  ([], [(4091581, 1093750504, 0)])]

theorem lane5_14Sweep : slices ⟨90, 169, 367, 194, 13, 18, 299, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 9 0) 5 14 13 5 16383 0 32 131072 15
  163840 [(0, 11), (0, 12), (0, 13), (0, 14)] [(14, 2)] [1721082] lane5_14Cuts 0 16 = true :=
  by decide +kernel

theorem lane5_14Table : hardAll true 69 (0) [1721082] = true :=
  by decide +kernel

theorem lane5_14Codes0 : codesOn true 69 (0) 0 5 lane5_14Cuts = true :=
  by decide +kernel

theorem lane5_14Codes : codes true 69 (0) lane5_14Cuts = true :=
  codes_all (n := 5) lane5_14Codes0 (by decide +kernel)

end AsIf.Trigamma
