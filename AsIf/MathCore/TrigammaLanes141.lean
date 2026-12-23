import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 141, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane19_0Cuts : Marks := [([], []),
  ([], []),
  ([], [(526855, 1092888931, 8), (526857, 1092888931, 6), (526871, 1092888932, 8), (526873, 1092888932, 6)]),
  ([(8, .rows (.rows .cell (.rows .cell (.rows .cell (.rows (.rows .cell (.rows .cell (.rows .cell (.rows .cell (.rows (.rows .cell .cell) .cell)))))
  .cell)))) .cell)], [(908920, 1092479460, 7), (908936, 1092479460, 7), (908952, 1092479461, 7)])]

theorem lane19_0Sweep : slices ⟨90, 153, 247, 134, 7, 4, 283, byLoss 113⟩ (poles 90 7) (bulk 90 36 10) (slow 90 9 0) 7 0 7 7 262128 14 524288 1 4 16
  [(3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (13, 0), (14, 0)] [(0, 15)] [] lane19_0Cuts 0 4 = true :=
  by decide +kernel

theorem lane19_0Table : hardAll true 83 (0) [] = true :=
  by decide +kernel

theorem lane19_0Codes0 : codesOn true 83 (0) 0 7 lane19_0Cuts = true :=
  by decide +kernel

theorem lane19_0Codes : codes true 83 (0) lane19_0Cuts = true :=
  codes_all (n := 7) lane19_0Codes0 (by decide +kernel)

def lane19_1Cuts : Marks := [([(5, .rows .cell (.rows .cell (.rows .cell (.rows (.rows (.rows (.rows (.rows (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell) .cell) .cell)
  .cell) .cell) .cell) .cell)))), (11, .rows .cell (.rows .cell (.rows .cell (.rows (.rows (.rows (.rows (.rows (.rows (.rows (.rows (.rows .cell
  .cell) .cell) .cell) .cell) .cell) .cell) .cell) .cell) .cell))))], [(1277989, 1097099916, 10), (1277995, 1097099916, 4), (1278005, 1097099916, 10),
  (1278011, 1097099916, 4), (1278021, 1097099917, 10), (1278027, 1097099917, 4), (1278037, 1097099917, 10), (1278043, 1097099917, 4)]),
  ([(6, .rows .cell (.rows .cell (.rows (.rows .cell (.rows .cell (.rows .cell (.rows .cell (.rows .cell (.rows (.rows (.rows .cell (.rows .cell (.rows
  .cell .cell))) .cell) .cell)))))) .cell))), (10, .rows .cell (.rows .cell (.rows (.rows .cell (.rows .cell (.rows .cell (.rows .cell (.rows .cell
  (.rows (.rows (.rows .cell (.rows .cell (.rows .cell .cell))) .cell) .cell)))))) .cell)))], [(1539270, 1094255073, 9), (1539274, 1094255073, 5),
  (1539286, 1094255073, 9), (1539290, 1094255073, 5), (1539302, 1094255074, 9), (1539306, 1094255074, 5), (1539318, 1094255074, 9)]),
  ([], []),
  ([(4, .rows .cell (.rows .cell (.rows (.rows (.rows (.rows .cell (.rows .cell (.rows (.rows .cell (.rows .cell (.rows .cell (.rows .cell (.rows .cell
  .cell))))) (.rows (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell) .cell) .cell)))) .cell) .cell) .cell))), (12, .rows .cell (.rows .cell
  (.rows (.rows (.rows (.rows .cell (.rows .cell (.rows (.rows .cell (.rows .cell (.rows .cell (.rows .cell (.rows .cell .cell))))) (.rows (.rows
  (.rows (.rows (.rows .cell .cell) .cell) .cell) .cell) .cell)))) .cell) .cell) .cell)))], [(2038740, 1100868069, 11), (2038748, 1100868069, 3),
  (2038756, 1100868069, 11), (2038764, 1100868069, 3), (2038772, 1100868069, 11), (2038780, 1100868069, 3), (2038788, 1100868069, 11), (2038796,
  1100868070, 3), (2038804, 1100868070, 11), (2038812, 1100868070, 3), (2038820, 1100868070, 11), (2038828, 1100868070, 3), (2038836, 1100868070, 11),
  (2038844, 1100868070, 3)])]

theorem lane19_1Sweep : slices ⟨90, 153, 247, 134, 7, 4, 283, byLoss 113⟩ (poles 90 7) (bulk 90 36 10) (slow 90 9 0) 7 0 7 7 262128 14 524288 1 4 16
  [(1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (13, 0), (14, 0)] [(0, 15)] [] lane19_1Cuts 4 8
  = true :=
  by decide +kernel

theorem lane19_1Table : hardAll true 83 (0) [] = true :=
  by decide +kernel

theorem lane19_1Codes0 : codesOn true 83 (0) 0 29 lane19_1Cuts = true :=
  by decide +kernel

theorem lane19_1Codes : codes true 83 (0) lane19_1Cuts = true :=
  codes_all (n := 29) lane19_1Codes0 (by decide +kernel)

def lane19_2Cuts : Marks := [([], []),
  ([(3, .rows .cell (.rows .cell (.rows .cell (.rows .cell (.rows .cell (.rows .cell (.rows .cell (.rows (.rows (.rows .cell (.rows (.rows .cell (.rows
  .cell .cell)) (.rows (.rows .cell .cell) .cell))) .cell) .cell)))))))), (13, .rows .cell (.rows .cell (.rows .cell (.rows .cell (.rows .cell (.rows
  .cell (.rows .cell (.rows (.rows (.rows .cell (.rows (.rows .cell (.rows .cell .cell)) (.rows (.rows .cell .cell) (.rows .cell .cell)))) .cell)
  .cell))))))))], [(2619683, 1107283582, 12), (2619693, 1107283582, 2), (2619699, 1107283582, 12), (2619709, 1107283582, 2), (2619715, 1107283582,
  12), (2619725, 1107283582, 2), (2619731, 1107283582, 12), (2619741, 1107283582, 2), (2619747, 1107283582, 12), (2619757, 1107283582, 2), (2619763,
  1107283582, 12), (2619773, 1107283582, 2), (2619779, 1107283583, 12), (2619789, 1107283583, 2), (2619795, 1107283583, 12), (2619805, 1107283583, 2),
  (2619811, 1107283583, 12), (2619821, 1107283583, 2), (2619827, 1107283583, 12), (2619837, 1107283583, 2), (2619843, 1107283583, 12), (2619853,
  1107283583, 2), (2619859, 1107283583, 12), (2619869, 1107283583, 2), (2619875, 1107283583, 12)]),
  ([], []),
  ([], [])]

theorem lane19_2Sweep : slices ⟨90, 153, 247, 134, 7, 4, 283, byLoss 113⟩ (poles 90 7) (bulk 90 36 10) (slow 90 9 0) 7 0 7 7 262128 14 524288 1 4 16
  [(1, 0), (2, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (13, 0), (14, 0)] [(0, 15)] [] lane19_2Cuts 8 12 = true :=
  by decide +kernel

theorem lane19_2Table : hardAll true 83 (0) [] = true :=
  by decide +kernel

theorem lane19_2Codes0 : codesOn true 83 (0) 0 25 lane19_2Cuts = true :=
  by decide +kernel

theorem lane19_2Codes : codes true 83 (0) lane19_2Cuts = true :=
  codes_all (n := 25) lane19_2Codes0 (by decide +kernel)

end AsIf.Trigamma
