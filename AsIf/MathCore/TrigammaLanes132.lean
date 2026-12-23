import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 132, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane17_5Cuts : Marks := [([(1, .cols .cell .cell), (2, .cols .cell (.cols .cell .cell))], [(4597207, 1094794491, 0)]),
  ([(1, .cols .cell .cell), (2, .cols .cell .cell)], [(4876630, 1095436198, 0)]),
  ([(2, .cols .cell .cell)], []),
  ([(1, .cols .cell .cell), (2, .cols .cell .cell)], [(5782548, 1097099913, 0), (5913811, 1098171895, 1)]),
  ([(1, .cols .cell .cell), (2, .cols .cell .cell)], []),
  ([], []),
  ([(1, .cols .cell .cell), (2, .cols .cell (.cols .cell .cell))], [(7712919, 1094794492, 0)]),
  ([(1, .cols .cell .cell), (2, .cols .cell .cell)], [])]

theorem lane17_5Sweep : slices ⟨90, 198, 335, 178, 16, 6, 328, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 11 0) 9 2 16 9 524227 13 131072 16 3
  24 [(13, 0), (13, 1), (13, 2)] [(2, 2)] [] lane17_5Cuts 8 16 = true :=
  by decide +kernel

theorem lane17_5Table : hardAll true 81 (0) [] = true :=
  by decide +kernel

theorem lane17_5Codes0 : codesOn true 81 (0) 0 5 lane17_5Cuts = true :=
  by decide +kernel

theorem lane17_5Codes : codes true 81 (0) lane17_5Cuts = true :=
  codes_all (n := 5) lane17_5Codes0 (by decide +kernel)

def lane17_6Cuts : Marks := [([], []),
  ([], [(720093, 1092707170, 0)]),
  ([], []),
  ([], [(2093722, 1093431766, 1)]),
  ([], []),
  ([], []),
  ([(1, .cols .cell (.cols .cell .cell))], [(3326681, 1093804390, 1)]),
  ([], [(3957851, 1093128794, 1)])]

theorem lane17_6Sweep : slices ⟨90, 198, 335, 178, 13, 6, 328, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 11 0) 9 2 13 9 524227 13 131072 24 3
  32 [(13, 0), (13, 1), (13, 2)] [(2, 2)] [] lane17_6Cuts 0 8 = true :=
  by decide +kernel

theorem lane17_6Table : hardAll true 81 (0) [] = true :=
  by decide +kernel

theorem lane17_6Codes0 : codesOn true 81 (0) 0 4 lane17_6Cuts = true :=
  by decide +kernel

theorem lane17_6Codes : codes true 81 (0) lane17_6Cuts = true :=
  codes_all (n := 4) lane17_6Codes0 (by decide +kernel)

end AsIf.Trigamma
