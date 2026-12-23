import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 134, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane17_10Cuts : Marks := [([(1, .cols .cell (.cols .cell .cell))], [(335725, 1098171892, 0)]),
  ([(1, .cols .cell .cell)], []),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([], [(1574700, 1097099912, 0), (1639405, 1098171893, 0), (1642728, 1094255069, 1)]),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([], [(2687274, 1095436196, 1), (2846635, 1096197374, 1)]),
  ([(1, .cols .cell (.cols .cell .cell))], [(3405736, 1094255070, 1)]),
  ([], [(3906799, 1099944236, 0)])]

theorem lane17_10Sweep : slices ⟨90, 198, 335, 178, 16, 6, 328, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 11 0) 9 2 16 9 524227 13 131072 40
  3 48 [(13, 0), (13, 1), (13, 2)] [(2, 2)] [] lane17_10Cuts 0 8 = true :=
  by decide +kernel

theorem lane17_10Table : hardAll true 81 (0) [] = true :=
  by decide +kernel

theorem lane17_10Codes0 : codesOn true 81 (0) 0 8 lane17_10Cuts = true :=
  by decide +kernel

theorem lane17_10Codes : codes true 81 (0) lane17_10Cuts = true :=
  codes_all (n := 8) lane17_10Codes0 (by decide +kernel)

def lane17_11Cuts : Marks := [([(1, .cols .cell .cell)], []),
  ([], []),
  ([], [(5693166, 1099178659, 0)]),
  ([], [(5782572, 1097099914, 0), (5913837, 1098171896, 0)]),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([(1, .cols .cell (.cols .cell .cell))], [(7712937, 1094794492, 1)]),
  ([], [(8144746, 1095436198, 1)])]

theorem lane17_11Sweep : slices ⟨90, 198, 335, 178, 16, 6, 328, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 11 0) 9 2 16 9 524227 13 131072 40
  3 48 [(13, 0), (13, 1), (13, 2)] [(2, 2)] [] lane17_11Cuts 8 16 = true :=
  by decide +kernel

theorem lane17_11Table : hardAll true 81 (0) [] = true :=
  by decide +kernel

theorem lane17_11Codes0 : codesOn true 81 (0) 0 5 lane17_11Cuts = true :=
  by decide +kernel

theorem lane17_11Codes : codes true 81 (0) lane17_11Cuts = true :=
  codes_all (n := 5) lane17_11Codes0 (by decide +kernel)

end AsIf.Trigamma
