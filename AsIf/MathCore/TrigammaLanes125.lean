import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 125, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane16_8Cuts : Marks := [([], [(306742, 1093128784, 1)]),
  ([(2, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell)], []),
  ([], [(1811772, 1092579841, 0)]),
  ([], []),
  ([], [(3002423, 1093001312, 1)]),
  ([(1, .cols .cell .cell)], []),
  ([], [])]

theorem lane16_8Sweep : slices ⟨90, 198, 373, 197, 13, 7, 328, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 11 0) 10 3 13 10 524167 12 65536 48
  4 64 [(12, 2), (12, 3)] [(3, 2)] [2111287] lane16_8Cuts 0 8 = true :=
  by decide +kernel

theorem lane16_8Table : hardAll true 80 (0) [2111287] = true :=
  by decide +kernel

theorem lane16_8Codes0 : codesOn true 80 (0) 0 3 lane16_8Cuts = true :=
  by decide +kernel

theorem lane16_8Codes : codes true 80 (0) lane16_8Cuts = true :=
  codes_all (n := 3) lane16_8Codes0 (by decide +kernel)

def lane16_9Cuts : Marks := [([(2, .cols .cell .cell)], []),
  ([], []),
  ([(2, .cols .cell .cell)], []),
  ([], [(6267068, 1092579844, 0)]),
  ([], []),
  ([], []),
  ([], [(7651642, 1092707170, 0)]),
  ([], [(8063548, 1092579845, 0), (8357177, 1092791043, 0)])]

theorem lane16_9Sweep : slices ⟨90, 198, 373, 197, 13, 7, 328, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 11 0) 10 3 13 10 524167 12 65536 48
  4 64 [(12, 2), (12, 3)] [(3, 2)] [] lane16_9Cuts 8 16 = true :=
  by decide +kernel

theorem lane16_9Table : hardAll true 80 (0) [] = true :=
  by decide +kernel

theorem lane16_9Codes0 : codesOn true 80 (0) 0 4 lane16_9Cuts = true :=
  by decide +kernel

theorem lane16_9Codes : codes true 80 (0) lane16_9Cuts = true :=
  codes_all (n := 4) lane16_9Codes0 (by decide +kernel)

end AsIf.Trigamma
