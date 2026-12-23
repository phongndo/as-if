import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 8, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane1_3Cuts : Marks := [([(32, .cols .cell (.cols .cell .cell))], [(533310, 1115799455, 31), (576716, 1113570482, 28), (586696, 1113104056, 28), (615577, 1111880216, 26),
  (688096, 1109460655, 22), (764252, 1107628642, 17), (803420, 1106472803, 14), (838661, 1105310408, 12), (858948, 1104706220, 11)]),
  ([(17, .cols .cell (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)))], [(4736976, 1115387300, 30), (4817956, 1111594649, 25), (4857656,
  1110223401, 23), (4924206, 1108409518, 19), (4955381, 1107720008, 17), (4997358, 1106537170, 14), (5035549, 1105282153, 12), (5105964, 1103374723,
  8), (5151792, 1102357689, 5), (5242387, 1100736714, 0)])]

theorem lane1_3Sweep : slices ⟨90, 420, 227, 124, 8, 22, 550, byLoss 142⟩ (poles 90 8) (bulk 90 13 10) (slow 90 20 8) 5 14 8 5 16383 0 2 524288 19
  1048576 [(0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(14, 32)] [4833695] lane1_3Cuts 0 2 = true :=
  by decide +kernel

theorem lane1_3Table : hardAll true 65 (0) [4833695] = true :=
  by decide +kernel

theorem lane1_3Codes0 : codesOn true 65 (0) 0 19 lane1_3Cuts = true :=
  by decide +kernel

theorem lane1_3Codes : codes true 65 (0) lane1_3Cuts = true :=
  codes_all (n := 19) lane1_3Codes0 (by decide +kernel)

def lane1_4Cuts : Marks := [([(12, .cols .cell (.cols .cell (.cols .cell .cell)))], [(1212453, 1098409579, 10), (1213575, 1098387807, 10), (1267174, 1097420870, 9), (1301072,
  1096876973, 8), (1414307, 1095373838, 4), (1468776, 1094794316, 3), (1507655, 1094428448, 1)]),
  ([], [(5431451, 1098041945, 10), (5490309, 1097050974, 8), (5516109, 1096662905, 7), (5559103, 1096071678, 6), (5602007, 1095544101, 5), (5636842,
  1095156978, 3), (5691993, 1094611726, 2), (5698232, 1094554874, 2)])]

theorem lane1_4Sweep : slices ⟨90, 420, 241, 131, 8, 22, 550, byLoss 142⟩ (poles 90 8) (bulk 90 13 10) (slow 90 20 8) 6 15 8 6 32767 0 2 1048576 19
  1572864 [(0, 12), (0, 13), (0, 14), (0, 15)] [(15, 16)] [5348031] lane1_4Cuts 0 2 = true :=
  by decide +kernel

theorem lane1_4Table : hardAll true 65 (0) [5348031] = true :=
  by decide +kernel

theorem lane1_4Codes0 : codesOn true 65 (0) 0 15 lane1_4Cuts = true :=
  by decide +kernel

theorem lane1_4Codes : codes true 65 (0) lane1_4Cuts = true :=
  codes_all (n := 15) lane1_4Codes0 (by decide +kernel)

def lane1_5Cuts : Marks := [([], [(1596102, 1093725218, 15), (1658048, 1093326210, 13), (1732786, 1092933695, 11), (1744906, 1092878458, 10), (1918101, 1092316538, 5), (1998291,
  1092187315, 3)]),
  ([], [(5848326, 1093441027, 13), (5881674, 1093251819, 12), (5963612, 1092863525, 10)])]

theorem lane1_5Sweep : slices ⟨90, 420, 241, 131, 8, 22, 550, byLoss 142⟩ (poles 90 8) (bulk 90 12 10) (slow 90 20 8) 6 15 8 6 32767 0 2 1572864 19
  2097152 [(0, 15)] [(15, 16)] [] lane1_5Cuts 0 2 = true :=
  by decide +kernel

theorem lane1_5Table : hardAll true 65 (0) [] = true :=
  by decide +kernel

theorem lane1_5Codes0 : codesOn true 65 (0) 0 9 lane1_5Cuts = true :=
  by decide +kernel

theorem lane1_5Codes : codes true 65 (0) lane1_5Cuts = true :=
  codes_all (n := 9) lane1_5Codes0 (by decide +kernel)

end AsIf.Trigamma
