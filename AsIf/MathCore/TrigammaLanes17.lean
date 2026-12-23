import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 17, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane3_2Cuts : Marks := [([(2, .cols .cell .cell), (4, .cols .cell .cell), (5, .cols .cell .cell), (9, .cols (.cols .cell .cell) .cell), (11, .cols .cell .cell), (13, .cols
  .cell .cell), (17, .cols .cell .cell), (21, .cols .cell .cell)], [(4205103, 1175674365, 15), (4324784, 1116195495, 1)]),
  ([(2, .cols .cell .cell), (4, .cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)), (5, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols
  .cell .cell), (10, .cols .cell .cell), (11, .cols (.cols .cell .cell) .cell), (12, .cols .cell .cell), (13, .cols .cell (.cols .cell .cell)), (14,
  .cols .cell .cell), (17, .cols .cell .cell)], [(5257318, 1168436780, 13), (5363370, 1117656084, 1), (5371566, 1116433540, 1)])]

theorem lane3_2Sweep : slices ⟨90, 247, 451, 236, 16, 20, 377, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 13 2) 5 14 16 5 16383 0 8 1 17
  131072 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(0, 6), (1,
  4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (12, 4), (13, 4), (14, 4), (0, 1)] [] lane3_2Cuts 4 6 = true :=
  by decide +kernel

theorem lane3_2Table : hardAll true 67 (0) [] = true :=
  by decide +kernel

theorem lane3_2Codes0 : codesOn true 67 (0) 0 5 lane3_2Cuts = true :=
  by decide +kernel

theorem lane3_2Codes : codes true 67 (0) lane3_2Cuts = true :=
  codes_all (n := 5) lane3_2Codes0 (by decide +kernel)

def lane3_3Cuts : Marks := [([(4, .cols .cell .cell), (5, .cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) .cell)), (7, .cols .cell .cell), (9, .cols (.cols
  .cell .cell) (.cols .cell .cell)), (10, .cols .cell .cell), (13, .cols .cell .cell), (17, .cols .cell .cell), (24, .cols .cell (.cols .cell (.cols
  (.cols .cell .cell) .cell))), (25, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell), (5, .cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell), (8, .cols .cell .cell), (9, .cols (.cols (.cols .cell
  (.cols .cell .cell)) .cell) .cell), (11, .cols .cell .cell), (12, .cols (.cols .cell .cell) .cell), (13, .cols .cell .cell), (15, .cols (.cols .cell
  .cell) .cell), (17, .cols .cell .cell), (18, .cols .cell .cell), (29, .cols .cell .cell)], [(7437848, 1122788825, 3), (7462742, 1117301822, 1)])]

theorem lane3_3Sweep : slices ⟨90, 247, 451, 236, 16, 20, 377, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 13 2) 5 14 16 5 16383 0 8 1 17
  131072 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(0, 6), (1,
  4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (12, 4), (13, 4), (14, 4), (0, 1)] [] lane3_3Cuts 6 8 = true :=
  by decide +kernel

theorem lane3_3Table : hardAll true 67 (0) [] = true :=
  by decide +kernel

theorem lane3_3Codes0 : codesOn true 67 (0) 0 2 lane3_3Cuts = true :=
  by decide +kernel

theorem lane3_3Codes : codes true 67 (0) lane3_3Cuts = true :=
  codes_all (n := 2) lane3_3Codes0 (by decide +kernel)

def lane3_4Cuts : Marks := [([(2, .cols .cell .cell), (3, .cols .cell (.cols .cell .cell)), (5, .cols .cell .cell)], [(209692, 1105438966, 1), (224300, 1103809547, 1), (224409,
  1103798595, 1)]),
  ([], []),
  ([(2, .cols (.cols .cell .cell) .cell), (3, .cols .cell .cell), (4, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell), (5, .cols .cell
  .cell)], [(2228247, 1116114440, 5), (2261284, 1110488100, 3)]),
  ([(2, .cols (.cols .cell .cell) .cell), (5, .cols .cell .cell)], [])]

theorem lane3_4Sweep : slices ⟨90, 247, 391, 206, 13, 20, 377, byLoss 113⟩ (poles 90 13) (bulk 90 13 10) (slow 90 13 2) 6 15 13 6 32767 0 8 131072 17
  262144 [(0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (0, 15)] [(14, 4), (15, 2)] [2321969] lane3_4Cuts 0 4 = true :=
  by decide +kernel

theorem lane3_4Table : hardAll true 67 (0) [2321969] = true :=
  by decide +kernel

theorem lane3_4Codes0 : codesOn true 67 (0) 0 5 lane3_4Cuts = true :=
  by decide +kernel

theorem lane3_4Codes : codes true 67 (0) lane3_4Cuts = true :=
  codes_all (n := 5) lane3_4Codes0 (by decide +kernel)

end AsIf.Trigamma
