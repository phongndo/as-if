import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 144, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane20_1Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([(4, .rows .cell (.rows .cell (.rows (.rows (.rows (.rows .cell (.rows .cell (.rows (.rows .cell (.rows .cell (.rows .cell (.rows .cell (.rows .cell
  (.rows .cell .cell)))))) (.rows (.rows (.rows (.rows (.rows (.rows .cell .cell) (.rows .cell .cell)) .cell) .cell) .cell) .cell)))) .cell) .cell)
  .cell)))], [(2038748, 1092479461, 3), (2038756, 1092479461, 3), (2038764, 1092479461, 3), (2038772, 1092479461, 3), (2038780, 1092479461, 3),
  (2038788, 1092479461, 3), (2038796, 1092479461, 3), (2038804, 1092479462, 3), (2038812, 1092479462, 3), (2038820, 1092479462, 3), (2038828,
  1092479462, 3), (2038836, 1092479462, 3), (2038844, 1092479462, 3)])]

theorem lane20_1Sweep : slices ⟨90, 153, 247, 134, 7, 3, 283, byLoss 113⟩ (poles 90 7) (bulk 90 38 10) (slow 90 9 0) 7 0 7 7 262136 15 1048576 1 3 8
  [(1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (13, 0), (14, 0), (15, 0)] [(0, 7)] [] lane20_1Cuts 4 8
  = true :=
  by decide +kernel

theorem lane20_1Table : hardAll true 84 (0) [] = true :=
  by decide +kernel

theorem lane20_1Codes0 : codesOn true 84 (0) 0 13 lane20_1Cuts = true :=
  by decide +kernel

theorem lane20_1Codes : codes true 84 (0) lane20_1Cuts = true :=
  codes_all (n := 13) lane20_1Codes0 (by decide +kernel)

def lane20_2Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane20_2Sweep : slices ⟨90, 153, 247, 134, 7, 3, 283, byLoss 113⟩ (poles 90 7) (bulk 90 38 10) (slow 90 9 0) 7 0 7 7 262136 15 1048576 1 3 8
  [(15, 0)] [(0, 7)] [] lane20_2Cuts 8 12 = true :=
  by decide +kernel

theorem lane20_2Table : hardAll true 84 (0) [] = true :=
  by decide +kernel

theorem lane20_2Codes0 : codesOn true 84 (0) 0 0 lane20_2Cuts = true :=
  by decide +kernel

theorem lane20_2Codes : codes true 84 (0) lane20_2Cuts = true :=
  codes_all (n := 0) lane20_2Codes0 (by decide +kernel)

def lane20_3Cuts : Marks := [([], []),
  ([], []),
  ([(3, .rows (.rows .cell (.rows .cell (.rows (.rows (.rows (.rows .cell (.rows (.rows (.rows (.rows (.rows (.rows .cell (.rows .cell .cell)) (.rows
  (.rows .cell .cell) (.rows .cell .cell))) (.rows (.rows (.rows .cell .cell) (.rows .cell .cell)) .cell)) .cell) .cell) .cell)) .cell) .cell)
  .cell))) .cell), (5, .rows (.rows .cell (.rows .cell (.rows (.rows (.rows (.rows .cell (.rows (.rows (.rows (.rows (.rows (.rows .cell (.rows .cell
  .cell)) (.rows (.rows .cell .cell) (.rows .cell .cell))) (.rows (.rows (.rows .cell .cell) (.rows .cell .cell)) .cell)) .cell) .cell) .cell)) .cell)
  .cell) .cell))) .cell)], [(3770389, 1094255074, 2), (3770395, 1094255074, 4), (3770397, 1094255074, 2), (3770403, 1094255074, 4), (3770405,
  1094255074, 2), (3770411, 1094255074, 4), (3770413, 1094255074, 2), (3770419, 1094255074, 4), (3770421, 1094255074, 2), (3770427, 1094255074, 4),
  (3770429, 1094255074, 2), (3770435, 1094255074, 4), (3770437, 1094255074, 2), (3770443, 1094255074, 4), (3770445, 1094255074, 2), (3770451,
  1094255074, 4), (3770453, 1094255074, 2), (3770459, 1094255074, 4), (3770461, 1094255074, 2), (3770467, 1094255074, 4), (3770469, 1094255074, 2),
  (3770475, 1094255075, 4), (3770477, 1094255075, 2), (3770483, 1094255075, 4), (3770485, 1094255075, 2), (3770491, 1094255075, 4), (3770493,
  1094255075, 2), (3770499, 1094255075, 4), (3770501, 1094255075, 2), (3770507, 1094255075, 4), (3770509, 1094255075, 2), (3770515, 1094255075, 4),
  (3770517, 1094255075, 2), (3770523, 1094255075, 4), (3770525, 1094255075, 2), (3770531, 1094255075, 4), (3770533, 1094255075, 2), (3770539,
  1094255075, 4), (3770541, 1094255075, 2), (3770547, 1094255075, 4), (3770549, 1094255075, 2), (3770555, 1094255075, 4), (3770557, 1094255075, 2)]),
  ([], [])]

theorem lane20_3Sweep : slices ⟨90, 153, 247, 134, 7, 3, 283, byLoss 113⟩ (poles 90 7) (bulk 90 38 10) (slow 90 9 0) 7 0 7 7 262136 15 1048576 1 3 8
  [(1, 0), (2, 0), (3, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (13, 0), (14, 0), (15, 0)] [(0, 7)] [] lane20_3Cuts 12
  16 = true :=
  by decide +kernel

theorem lane20_3Table : hardAll true 84 (0) [] = true :=
  by decide +kernel

theorem lane20_3Codes0 : codesOn true 84 (0) 0 40 lane20_3Cuts = true :=
  by decide +kernel

theorem lane20_3Codes1 : codesOn true 84 (0) 40 3 lane20_3Cuts = true :=
  by decide +kernel

theorem lane20_3Codes : codes true 84 (0) lane20_3Cuts = true :=
  codes_all (n := 40+3) (codesOn_add lane20_3Codes0 lane20_3Codes1) (by decide +kernel)

def lane20_4Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane20_4Sweep : slices ⟨90, 153, 247, 134, 7, 3, 283, byLoss 113⟩ (poles 90 7) (bulk 90 38 10) (slow 90 9 0) 7 0 7 7 262136 15 1048576 1 3 8
  [(15, 0)] [(0, 7)] [] lane20_4Cuts 16 20 = true :=
  by decide +kernel

theorem lane20_4Table : hardAll true 84 (0) [] = true :=
  by decide +kernel

theorem lane20_4Codes0 : codesOn true 84 (0) 0 0 lane20_4Cuts = true :=
  by decide +kernel

theorem lane20_4Codes : codes true 84 (0) lane20_4Cuts = true :=
  codes_all (n := 0) lane20_4Codes0 (by decide +kernel)

end AsIf.Trigamma
