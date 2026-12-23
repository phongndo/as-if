import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 131, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane17_3Cuts : Marks := [([(4, .cols .cell .cell)], [(4581519, 1101992681, 0)]),
  ([], []),
  ([(3, .cols .cell .cell)], [(5701259, 1108696681, 2), (5705166, 1103376419, 0)]),
  ([], []),
  ([(2, .cols .cell .cell)], [(6807501, 1105100984, 1)]),
  ([], [(6921354, 1110550690, 2), (6921418, 1110550691, 2)]),
  ([], []),
  ([], [])]

theorem lane17_3Sweep : slices ⟨90, 198, 335, 178, 16, 6, 328, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 11 0) 9 1 16 9 524225 13 131072 8 3
  16 [(13, 0), (13, 1)] [(1, 4)] [] lane17_3Cuts 8 16 = true :=
  by decide +kernel

theorem lane17_3Table : hardAll true 81 (0) [] = true :=
  by decide +kernel

theorem lane17_3Codes0 : codesOn true 81 (0) 0 6 lane17_3Cuts = true :=
  by decide +kernel

theorem lane17_3Codes : codes true 81 (0) lane17_3Cuts = true :=
  codes_all (n := 6) lane17_3Codes0 (by decide +kernel)

def lane17_4Cuts : Marks := [([(2, .cols .cell (.cols .cell .cell))], []),
  ([(2, .cols .cell (.cols .cell .cell))], [(973847, 1094794489, 0)]),
  ([(2, .cols .cell .cell)], [(1118230, 1095436196, 0)]),
  ([(1, .cols .cell .cell), (2, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell)], [(2491799, 1094794490, 0)]),
  ([(2, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell)], [(3575952, 1100868067, 1)]),
  ([(1, .cols .cell .cell), (2, .cols .cell .cell)], [])]

theorem lane17_4Sweep : slices ⟨90, 198, 335, 178, 16, 6, 328, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 11 0) 9 2 16 9 524227 13 131072 16 3
  24 [(13, 0), (13, 1), (13, 2)] [(2, 2)] [] lane17_4Cuts 0 8 = true :=
  by decide +kernel

theorem lane17_4Table : hardAll true 81 (0) [] = true :=
  by decide +kernel

theorem lane17_4Codes0 : codesOn true 81 (0) 0 4 lane17_4Cuts = true :=
  by decide +kernel

theorem lane17_4Codes : codes true 81 (0) lane17_4Cuts = true :=
  codes_all (n := 4) lane17_4Codes0 (by decide +kernel)

end AsIf.Trigamma
