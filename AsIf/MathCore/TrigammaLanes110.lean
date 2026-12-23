import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 110, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane14_11Cuts : Marks := [([], []),
  ([], [(4820269, 1093310342, 0)]),
  ([], []),
  ([], []),
  ([], [(6673197, 1093310347, 0)]),
  ([], [(6988581, 1093031718, 0), (7204631, 1092688314, 1)]),
  ([], [(7700760, 1092707145, 1)]),
  ([(1, .cols .cell .cell)], [(8383794, 1093518073, 0)])]

theorem lane14_11Sweep : slices ⟨90, 198, 373, 197, 13, 9, 328, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 11 0) 10 5 13 10 523807 10 16384
  256 6 320 [(10, 4), (10, 5)] [(5, 2)] [] lane14_11Cuts 8 16 = true :=
  by decide +kernel

theorem lane14_11Table : hardAll true 78 (0) [] = true :=
  by decide +kernel

theorem lane14_11Codes0 : codesOn true 78 (0) 0 6 lane14_11Cuts = true :=
  by decide +kernel

theorem lane14_11Codes : codes true 78 (0) lane14_11Cuts = true :=
  codes_all (n := 6) lane14_11Codes0 (by decide +kernel)

def lane14_12Cuts : Marks := [([(1, .cols (.cols .cell .cell) .cell)], [(31076, 1097612616, 1), (259443, 1099449377, 0)]),
  ([], []),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols (.cols .cell .cell) .cell)], [(2142034, 1095614480, 2)]),
  ([(2, .cols .cell .cell)], [(2933087, 1096978432, 2)]),
  ([(1, .cols (.cols .cell .cell) .cell)], [(3265363, 1095706537, 2)]),
  ([], [(3898728, 1098171856, 1)])]

theorem lane14_12Sweep : slices ⟨90, 198, 373, 197, 13, 9, 328, byLoss 113⟩ (poles 90 13) (bulk 90 13 10) (slow 90 11 0) 10 4 13 10 523791 10 16384
  320 6 384 [(10, 1), (10, 2), (10, 3), (10, 4)] [(4, 4)] [] lane14_12Cuts 0 8 = true :=
  by decide +kernel

theorem lane14_12Table : hardAll true 78 (0) [] = true :=
  by decide +kernel

theorem lane14_12Codes0 : codesOn true 78 (0) 0 6 lane14_12Cuts = true :=
  by decide +kernel

theorem lane14_12Codes : codes true 78 (0) lane14_12Cuts = true :=
  codes_all (n := 6) lane14_12Codes0 (by decide +kernel)

end AsIf.Trigamma
