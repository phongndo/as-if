import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 123, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane16_4Cuts : Marks := [([(3, .cols .cell .cell)], []),
  ([(4, .cols (.cols .cell .cell) .cell)], [(427419, 1104189784, 1)]),
  ([(3, .cols .cell .cell), (4, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([(3, .cols .cell .cell)], []),
  ([(3, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], [(1799326, 1101992677, 0)]),
  ([], []),
  ([(4, .cols (.cols .cell .cell) .cell)], [(2251933, 1102647710, 0)]),
  ([], []),
  ([(3, .cols .cell .cell)], []),
  ([(3, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], [(3546128, 1116129704, 3)]),
  ([], []),
  ([], [(4166929, 1114662422, 3)])]

theorem lane16_4Sweep : slices ⟨90, 153, 283, 152, 16, 7, 283, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 9 0) 8 2 16 8 262019 11 65536 16 4
  32 [(11, 0), (11, 1), (11, 2)] [(2, 4)] [] lane16_4Cuts 0 16 = true :=
  by decide +kernel

theorem lane16_4Table : hardAll true 80 (0) [] = true :=
  by decide +kernel

theorem lane16_4Codes0 : codesOn true 80 (0) 0 5 lane16_4Cuts = true :=
  by decide +kernel

theorem lane16_4Codes : codes true 80 (0) lane16_4Cuts = true :=
  codes_all (n := 5) lane16_4Codes0 (by decide +kernel)

def lane16_5Cuts : Marks := [([(3, .cols .cell .cell)], []),
  ([(3, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell), (3, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([(2, .cols (.cols .cell .cell) .cell)], [(5703832, 1107283578, 1)]),
  ([(2, .cols .cell .cell), (3, .cols .cell .cell)], [(5897874, 1113060874, 3)]),
  ([(4, .cols (.cols .cell .cell) (.cols .cell .cell))], []),
  ([], []),
  ([], []),
  ([(4, .cols (.cols .cell .cell) .cell)], [(6927894, 1108696679, 2), (6930204, 1103376416, 0)]),
  ([(2, .cols (.cols .cell .cell) .cell), (3, .cols .cell .cell)], []),
  ([], []),
  ([], [(7621396, 1110550689, 2)]),
  ([(3, .cols .cell .cell)], []),
  ([], [])]

theorem lane16_5Sweep : slices ⟨90, 153, 283, 152, 16, 7, 283, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 9 0) 8 2 16 8 262019 11 65536 16 4
  32 [(11, 0), (11, 1), (11, 2)] [(2, 4)] [] lane16_5Cuts 16 32 = true :=
  by decide +kernel

theorem lane16_5Table : hardAll true 80 (0) [] = true :=
  by decide +kernel

theorem lane16_5Codes0 : codesOn true 80 (0) 0 5 lane16_5Cuts = true :=
  by decide +kernel

theorem lane16_5Codes : codes true 80 (0) lane16_5Cuts = true :=
  codes_all (n := 5) lane16_5Codes0 (by decide +kernel)

end AsIf.Trigamma
