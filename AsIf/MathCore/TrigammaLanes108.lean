import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 108, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane14_7Cuts : Marks := [([(3, .cols .cell (.cols .cell .cell)), (4, .cols .cell .cell)], []),
  ([], [(4976824, 1094794456, 0)]),
  ([], [(5277861, 1096517872, 1)]),
  ([(3, .cols .cell (.cols .cell .cell))], []),
  ([(4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], [(7271077, 1096517876, 1)]),
  ([], [(7404212, 1095101552, 0)]),
  ([(2, .cols .cell .cell)], [])]

theorem lane14_7Sweep : slices ⟨90, 198, 373, 197, 13, 9, 328, byLoss 113⟩ (poles 90 13) (bulk 90 13 10) (slow 90 11 0) 10 4 13 10 523791 10 16384 128
  6 192 [(10, 2), (10, 3), (10, 4)] [(4, 4)] [] lane14_7Cuts 8 16 = true :=
  by decide +kernel

theorem lane14_7Table : hardAll true 78 (0) [] = true :=
  by decide +kernel

theorem lane14_7Codes0 : codesOn true 78 (0) 0 4 lane14_7Cuts = true :=
  by decide +kernel

theorem lane14_7Codes : codes true 78 (0) lane14_7Cuts = true :=
  codes_all (n := 4) lane14_7Codes0 (by decide +kernel)

def lane14_8Cuts : Marks := [([], [(484094, 1092480961, 0)]),
  ([], [(568020, 1093271967, 1), (601793, 1094194072, 1), (872162, 1092838154, 0), (1016037, 1092768730, 0)]),
  ([], [(1523423, 1092915596, 1)]),
  ([], []),
  ([], [(2201282, 1094134496, 1)]),
  ([], [(2810068, 1093271979, 1), (2867394, 1094134499, 1)]),
  ([], []),
  ([], [])]

theorem lane14_8Sweep : slices ⟨90, 198, 373, 197, 13, 9, 328, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 11 0) 10 5 13 10 523807 10 16384 192
  6 256 [(10, 5)] [(5, 2)] [] lane14_8Cuts 0 8 = true :=
  by decide +kernel

theorem lane14_8Table : hardAll true 78 (0) [] = true :=
  by decide +kernel

theorem lane14_8Codes0 : codesOn true 78 (0) 0 9 lane14_8Cuts = true :=
  by decide +kernel

theorem lane14_8Codes : codes true 78 (0) lane14_8Cuts = true :=
  codes_all (n := 9) lane14_8Codes0 (by decide +kernel)

end AsIf.Trigamma
