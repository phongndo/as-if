import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 121, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane15_17Cuts : Marks := [([(13, .cols .cell .cell), (18, .cols .cell .cell)], [(2245097, 1123972483, 15), (2979818, 1124777547, 15)]),
  ([(13, .cols .cell .cell), (18, .cols .cell .cell)], [(3324919, 1145772184, 8), (3325175, 1145772185, 8), (3664627, 1136888828, 11)])]

theorem lane15_17Sweep : slices ⟨90, 266, 511, 266, 14, 8, 396, byLoss 113⟩ (poles 90 14) (bulk 90 14 10) (slow 90 14 0) 13 2 14 13 1048323 12 32768
  224 5 256 [(12, 0), (12, 1), (12, 2)] [(2, 3), (1, 5), (0, 10)] [] lane15_17Cuts 2 4 = true :=
  by decide +kernel

theorem lane15_17Table : hardAll true 79 (0) [] = true :=
  by decide +kernel

theorem lane15_17Codes0 : codesOn true 79 (0) 0 5 lane15_17Cuts = true :=
  by decide +kernel

theorem lane15_17Codes : codes true 79 (0) lane15_17Cuts = true :=
  codes_all (n := 5) lane15_17Codes0 (by decide +kernel)

def lane15_18Cuts : Marks := [([(11, .cols .cell .cell)], [(4245741, 1127800249, 14)]),
  ([(7, .rows .cell (.rows (.rows .cell (.rows (.rows .cell (.rows .cell (.rows (.rows (.rows (.rows .cell (.rows .cell .cell)) (.rows (.rows .cell
  .cell) (.rows .cell .cell))) .cell) .cell))) .cell)) .cell)), (16, .cols .cell (.cols .cell .cell)), (18, .cols .cell .cell)], [(5948665,
  1151834227, 6), (5948921, 1151834227, 6), (5949177, 1151834227, 6), (5949433, 1151834227, 6), (5949689, 1151834227, 6), (5949945, 1151834227, 6),
  (5950201, 1151834228, 6), (5950457, 1151834228, 6), (5950713, 1151834228, 6), (5950969, 1151834228, 6), (5951225, 1151834228, 6), (6044908,
  1126640508, 14)])]

theorem lane15_18Sweep : slices ⟨90, 266, 511, 266, 14, 8, 396, byLoss 113⟩ (poles 90 14) (bulk 90 14 10) (slow 90 14 0) 13 2 14 13 1048323 12 32768
  224 5 256 [(1, 0), (2, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (12, 1), (12, 2)] [(2, 3), (1, 5), (0, 10)] []
  lane15_18Cuts 4 6 = true :=
  by decide +kernel

theorem lane15_18Table : hardAll true 79 (0) [] = true :=
  by decide +kernel

theorem lane15_18Codes0 : codesOn true 79 (0) 0 13 lane15_18Cuts = true :=
  by decide +kernel

theorem lane15_18Codes : codes true 79 (0) lane15_18Cuts = true :=
  codes_all (n := 13) lane15_18Codes0 (by decide +kernel)

def lane15_19Cuts : Marks := [([(16, .cols .cell .cell), (18, .cols (.cols .cell .cell) .cell)], []),
  ([(8, .rows (.rows .cell (.rows (.rows (.rows .cell (.rows (.rows (.rows (.rows .cell (.rows (.rows .cell .cell) (.rows .cell .cell))) .cell) .cell)
  .cell)) .cell) .cell)) .cell), (18, .cols .cell .cell)], [(7630322, 1135138463, 11), (7636728, 1149266298, 7), (7636984, 1149266298, 7), (7637240,
  1149266298, 7), (7637496, 1149266298, 7), (7637752, 1149266298, 7), (7638008, 1149266299, 7), (7638264, 1149266299, 7), (7638520, 1149266299, 7),
  (7638776, 1149266299, 7), (7639032, 1149266299, 7)])]

theorem lane15_19Sweep : slices ⟨90, 266, 511, 266, 14, 8, 396, byLoss 113⟩ (poles 90 14) (bulk 90 14 10) (slow 90 14 0) 13 2 14 13 1048323 12 32768
  224 5 256 [(1, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (12, 1), (12, 2)] [(2, 3), (1, 5), (0, 10)] []
  lane15_19Cuts 6 8 = true :=
  by decide +kernel

theorem lane15_19Table : hardAll true 79 (0) [] = true :=
  by decide +kernel

theorem lane15_19Codes0 : codesOn true 79 (0) 0 11 lane15_19Cuts = true :=
  by decide +kernel

theorem lane15_19Codes : codes true 79 (0) lane15_19Cuts = true :=
  codes_all (n := 11) lane15_19Codes0 (by decide +kernel)

end AsIf.Trigamma
