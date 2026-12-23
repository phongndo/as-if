import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 9, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane1_6Cuts : Marks := [([], [(2176072, 1092171426, 13), (2239653, 1092255672, 11), (2303268, 1092389180, 9), (2402366, 1092701406, 6)]),
  ([], [(6350141, 1092239576, 14), (6354644, 1092242840, 14), (6372196, 1092257834, 13), (6379000, 1092264621, 13), (6474307, 1092418014, 10), (6583573,
  1092734770, 7), (6633732, 1092934966, 5), (6654982, 1093030987, 4)])]

theorem lane1_6Sweep : slices ⟨90, 420, 241, 131, 8, 22, 550, byLoss 142⟩ (poles 90 8) (bulk 90 12 10) (slow 90 20 8) 6 15 8 6 32767 0 2 2097152 19
  2621440 [(0, 15)] [(15, 16)] [] lane1_6Cuts 0 2 = true :=
  by decide +kernel

theorem lane1_6Table : hardAll true 65 (0) [] = true :=
  by decide +kernel

theorem lane1_6Codes0 : codesOn true 65 (0) 0 12 lane1_6Cuts = true :=
  by decide +kernel

theorem lane1_6Codes : codes true 65 (0) lane1_6Cuts = true :=
  codes_all (n := 12) lane1_6Codes0 (by decide +kernel)

def lane1_7Cuts : Marks := [([(4, .cols (.cols .cell .cell) .cell)], [(2711879, 1094694915, 13), (2808097, 1095745126, 10), (2860321, 1096434840, 8), (2921995, 1097380114, 6),
  (3043874, 1099341387, 3)]),
  ([(5, .cols .cell (.cols .cell (.cols .cell .cell)))], [(6851632, 1094286222, 14), (6939809, 1095111031, 12), (7080986, 1096897331, 7), (7101512,
  1097216204, 7), (7113825, 1097415927, 6), (7219303, 1099166730, 3), (7225417, 1099234322, 3), (7314571, 1100364959, 0)])]

theorem lane1_7Sweep : slices ⟨90, 420, 241, 131, 8, 22, 550, byLoss 142⟩ (poles 90 8) (bulk 90 13 10) (slow 90 20 8) 6 15 8 6 32767 0 2 2621440 19
  3145728 [(0, 12), (0, 13), (0, 14), (0, 15)] [(15, 16)] [] lane1_7Cuts 0 2 = true :=
  by decide +kernel

theorem lane1_7Table : hardAll true 65 (0) [] = true :=
  by decide +kernel

theorem lane1_7Codes0 : codesOn true 65 (0) 0 13 lane1_7Cuts = true :=
  by decide +kernel

theorem lane1_7Codes : codes true 65 (0) lane1_7Cuts = true :=
  codes_all (n := 13) lane1_7Codes0 (by decide +kernel)

def lane1_8Cuts : Marks := [([(15, .cols .cell .cell), (16, .cols .cell (.cols .cell .cell))], [(3258915, 1102810154, 25), (3338246, 1104823510, 20), (3355151, 1105329579, 19),
  (3358007, 1105418174, 19), (3522432, 1109953784, 9), (3531770, 1110242538, 8), (3534431, 1110327088, 8), (3603217, 1112926960, 4), (3657810,
  1115714409, 0)]),
  ([], [(7386470, 1101518674, 29), (7472231, 1103281014, 23), (7592723, 1106813572, 16), (7594557, 1106880292, 16), (7737753, 1110639160, 7)])]

theorem lane1_8Sweep : slices ⟨90, 420, 227, 124, 8, 22, 550, byLoss 142⟩ (poles 90 8) (bulk 90 13 10) (slow 90 20 8) 5 14 8 5 16383 0 2 3145728 19
  3670016 [(0, 12), (0, 13), (0, 14)] [(14, 32)] [] lane1_8Cuts 0 2 = true :=
  by decide +kernel

theorem lane1_8Table : hardAll true 65 (0) [] = true :=
  by decide +kernel

theorem lane1_8Codes0 : codesOn true 65 (0) 0 14 lane1_8Cuts = true :=
  by decide +kernel

theorem lane1_8Codes : codes true 65 (0) lane1_8Cuts = true :=
  codes_all (n := 14) lane1_8Codes0 (by decide +kernel)

end AsIf.Trigamma
