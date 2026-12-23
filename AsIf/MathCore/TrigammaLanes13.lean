import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 13, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane2_6Cuts : Marks := [([(12, .cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))) .cell)], [(658405, 1096792344, 7), (727383, 1095084699, 3), (745425,
  1094730406, 2)]),
  ([], [(2825699, 1095097488, 3)]),
  ([], [(4829437, 1097585649, 9), (4853675, 1096827372, 7), (4980421, 1094107563, 0)]),
  ([(2, .cols .cell .cell)], [(6887619, 1098978757, 11), (6906138, 1098325548, 10), (6966093, 1096416528, 6)])]

theorem lane2_6Sweep : slices ⟨90, 320, 227, 124, 8, 21, 450, byLoss 142⟩ (poles 90 8) (bulk 90 13 10) (slow 90 16 6) 5 14 8 5 16383 0 4 524288 18
  786432 [(0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(14, 16)] [] lane2_6Cuts 0 4 = true :=
  by decide +kernel

theorem lane2_6Table : hardAll true 66 (0) [] = true :=
  by decide +kernel

theorem lane2_6Codes0 : codesOn true 66 (0) 0 10 lane2_6Cuts = true :=
  by decide +kernel

theorem lane2_6Codes : codes true 66 (0) lane2_6Cuts = true :=
  codes_all (n := 10) lane2_6Codes0 (by decide +kernel)

def lane2_7Cuts : Marks := [([], [(855311, 1093184872, 11), (900951, 1092790569, 9)]),
  ([], [(2947589, 1093270434, 12), (2974960, 1093010649, 10), (2999273, 1092817625, 8), (3088590, 1092380502, 3), (3106583, 1092340228, 2)]),
  ([], [(4987607, 1094001436, 15), (5066215, 1093088180, 10), (5193941, 1092385242, 2)]),
  ([], [(7238403, 1092591390, 6), (7307464, 1092372979, 1)])]

theorem lane2_7Sweep : slices ⟨90, 320, 227, 124, 8, 21, 450, byLoss 142⟩ (poles 90 8) (bulk 90 12 10) (slow 90 16 6) 5 14 8 5 16383 0 4 786432 18
  1048576 [(0, 14)] [(14, 16)] [] lane2_7Cuts 0 4 = true :=
  by decide +kernel

theorem lane2_7Table : hardAll true 66 (0) [] = true :=
  by decide +kernel

theorem lane2_7Codes0 : codesOn true 66 (0) 0 12 lane2_7Cuts = true :=
  by decide +kernel

theorem lane2_7Codes : codes true 66 (0) lane2_7Cuts = true :=
  codes_all (n := 12) lane2_7Codes0 (by decide +kernel)

def lane2_8Cuts : Marks := [([], [(1111094, 1092362973, 12), (1124145, 1092405690, 11)]),
  ([], [(3147844, 1092305234, 15), (3332004, 1093157237, 4)]),
  ([], [(5296866, 1092398448, 12), (5315988, 1092455784, 11), (5334000, 1092526085, 10), (5345397, 1092578922, 9), (5345910, 1092581455, 9), (5428394,
  1093174077, 4)]),
  ([], [(7377995, 1092382397, 13), (7411104, 1092467314, 11), (7449370, 1092632088, 9), (7556786, 1093522889, 2)])]

theorem lane2_8Sweep : slices ⟨90, 320, 227, 124, 8, 21, 450, byLoss 142⟩ (poles 90 8) (bulk 90 12 10) (slow 90 16 6) 5 14 8 5 16383 0 4 1048576 18
  1310720 [(0, 14)] [(14, 16)] [] lane2_8Cuts 0 4 = true :=
  by decide +kernel

theorem lane2_8Table : hardAll true 66 (0) [] = true :=
  by decide +kernel

theorem lane2_8Codes0 : codesOn true 66 (0) 0 14 lane2_8Cuts = true :=
  by decide +kernel

theorem lane2_8Codes : codes true 66 (0) lane2_8Cuts = true :=
  codes_all (n := 14) lane2_8Codes0 (by decide +kernel)

end AsIf.Trigamma
