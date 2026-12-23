import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 114, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane15_1Cuts : Marks := [([(4, .cols .cell .cell), (6, .cols .cell .cell)], []),
  ([(3, .cols (.cols .cell .cell) .cell), (4, .cols .cell .cell), (6, .cols .cell .cell), (9, .cols (.rows (.rows (.rows .cell (.rows (.rows .cell
  (.rows (.rows .cell (.rows .cell (.rows .cell (.rows .cell .cell)))) .cell)) .cell)) .cell) .cell) .cell)], [(3324681, 1145772184, 8), (3325193,
  1145772185, 8), (3664653, 1136888828, 6)])]

theorem lane15_1Sweep : slices ⟨90, 266, 511, 266, 14, 8, 396, byLoss 113⟩ (poles 90 14) (bulk 90 14 10) (slow 90 14 0) 13 2 14 13 1048323 12 32768 1
  5 32 [(2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (12, 1), (12, 2)] [(0, 8), (1, 5), (2, 3), (0, 1)]
  [3324937] lane15_1Cuts 2 4 = true :=
  by decide +kernel

theorem lane15_1Table : hardAll true 79 (0) [3324937] = true :=
  by decide +kernel

theorem lane15_1Codes0 : codesOn true 79 (0) 0 3 lane15_1Cuts = true :=
  by decide +kernel

theorem lane15_1Codes : codes true 79 (0) lane15_1Cuts = true :=
  codes_all (n := 3) lane15_1Codes0 (by decide +kernel)

def lane15_2Cuts : Marks := [([(3, .cols (.cols .cell .cell) .cell), (8, .cols .cell .cell)], [(4245779, 1127800249, 3)]),
  ([(4, .cols .cell .cell), (5, .cols .cell .cell), (11, .rows .cell (.rows (.rows .cell (.rows (.rows .cell (.rows .cell (.rows (.rows (.rows (.rows
  .cell (.rows .cell .cell)) (.rows (.rows .cell .cell) (.rows .cell .cell))) .cell) .cell))) .cell)) .cell))], [(5948679, 1151834227, 10), (5948935,
  1151834227, 10), (5949191, 1151834227, 10), (5949447, 1151834227, 10), (5949703, 1151834227, 10), (5949959, 1151834227, 10), (5950215, 1151834228,
  10), (5950471, 1151834228, 10), (5950727, 1151834228, 10), (5950983, 1151834228, 10), (5951239, 1151834228, 10)])]

theorem lane15_2Sweep : slices ⟨90, 266, 511, 266, 14, 8, 396, byLoss 113⟩ (poles 90 14) (bulk 90 14 10) (slow 90 14 0) 13 2 14 13 1048323 12 32768 1
  5 32 [(1, 0), (2, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (12, 1), (12, 2)] [(0, 8), (1, 5), (2, 3), (0, 1)]
  [6044948] lane15_2Cuts 4 6 = true :=
  by decide +kernel

theorem lane15_2Table : hardAll true 79 (0) [6044948] = true :=
  by decide +kernel

theorem lane15_2Codes0 : codesOn true 79 (0) 0 12 lane15_2Cuts = true :=
  by decide +kernel

theorem lane15_2Codes : codes true 79 (0) lane15_2Cuts = true :=
  codes_all (n := 12) lane15_2Codes0 (by decide +kernel)

def lane15_3Cuts : Marks := [([(3, .cols .cell .cell), (4, .cols .cell .cell), (5, .cols .cell .cell)], [(6365208, 1122648129, 2), (7178519, 1123972483, 2)]),
  ([(7, .cols .cell .cell), (10, .rows (.rows .cell (.rows (.rows (.rows .cell (.rows (.rows (.rows (.rows .cell (.rows (.rows .cell .cell) (.rows .cell
  .cell))) .cell) .cell) .cell)) .cell) .cell)) .cell)], [(7630350, 1135138463, 6), (7636744, 1149266298, 9), (7637000, 1149266298, 9), (7637256,
  1149266298, 9), (7637512, 1149266298, 9), (7637768, 1149266298, 9), (7638024, 1149266299, 9), (7638280, 1149266299, 9), (7638536, 1149266299, 9),
  (7638792, 1149266299, 9), (7639048, 1149266299, 9)])]

theorem lane15_3Sweep : slices ⟨90, 266, 511, 266, 14, 8, 396, byLoss 113⟩ (poles 90 14) (bulk 90 14 10) (slow 90 14 0) 13 2 14 13 1048323 12 32768 1
  5 32 [(1, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (12, 1), (12, 2)] [(0, 8), (1, 5), (2, 3), (0, 1)]
  [] lane15_3Cuts 6 8 = true :=
  by decide +kernel

theorem lane15_3Table : hardAll true 79 (0) [] = true :=
  by decide +kernel

theorem lane15_3Codes0 : codesOn true 79 (0) 0 13 lane15_3Cuts = true :=
  by decide +kernel

theorem lane15_3Codes : codes true 79 (0) lane15_3Cuts = true :=
  codes_all (n := 13) lane15_3Codes0 (by decide +kernel)

end AsIf.Trigamma
