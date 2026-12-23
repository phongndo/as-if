import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 99, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane13_7Cuts : Marks := [([(3, .cols .cell (.cols .cell .cell))], [(4224279, 1099591856, 3)]),
  ([(4, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([(2, .cols .cell .cell)], [(6326598, 1096743200, 1)]),
  ([(3, .cols .cell (.cols .cell .cell))], [(6979924, 1095994710, 1)]),
  ([(3, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([], [(7883080, 1096629323, 1)])]

theorem lane13_7Sweep : slices ⟨90, 198, 373, 197, 13, 10, 328, byLoss 113⟩ (poles 90 13) (bulk 90 13 10) (slow 90 11 0) 10 5 13 10 523295 9 8192 256
  7 384 [(9, 2), (9, 3), (9, 4), (9, 5)] [(5, 4)] [] lane13_7Cuts 8 16 = true :=
  by decide +kernel

theorem lane13_7Table : hardAll true 77 (0) [] = true :=
  by decide +kernel

theorem lane13_7Codes0 : codesOn true 77 (0) 0 4 lane13_7Cuts = true :=
  by decide +kernel

theorem lane13_7Codes : codes true 77 (0) lane13_7Cuts = true :=
  codes_all (n := 4) lane13_7Codes0 (by decide +kernel)

def lane13_8Cuts : Marks := [([], [(148895, 1093452818, 1)]),
  ([], []),
  ([], []),
  ([(2, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(1617367, 1092644843, 0)]),
  ([], []),
  ([], []),
  ([(2, .cols .cell .cell)], []),
  ([(1, .cols .cell .cell)], [(3922431, 1092479472, 0), (3933669, 1092550712, 0), (4066717, 1093496021, 1)])]

theorem lane13_8Sweep : slices ⟨90, 198, 373, 197, 13, 10, 328, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 11 0) 10 6 13 10 523327 9 8192 384
  7 512 [(9, 3), (9, 4), (9, 5), (9, 6)] [(6, 2)] [23982, 3724693] lane13_8Cuts 0 8 = true :=
  by decide +kernel

theorem lane13_8Table : hardAll true 77 (0) [23982, 3724693] = true :=
  by decide +kernel

theorem lane13_8Codes0 : codesOn true 77 (0) 0 5 lane13_8Cuts = true :=
  by decide +kernel

theorem lane13_8Codes : codes true 77 (0) lane13_8Cuts = true :=
  codes_all (n := 5) lane13_8Codes0 (by decide +kernel)

end AsIf.Trigamma
