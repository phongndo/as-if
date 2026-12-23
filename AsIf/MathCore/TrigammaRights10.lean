import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from 2^-22 to 2^33, part 10, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def right60_0Cuts : Marks := [([], [(47672, 1132371682, 29), (78854, 1132249702, 27), (98261, 1132174462, 26), (152899, 1131965381, 22), (271132, 1131526409, 15), (421977,
  1130991804, 6), (443038, 1130919333, 4)]),
  ([], [(710795, 1130041386, 20), (732687, 1129973003, 19), (745969, 1129931755, 18), (879381, 1129527211, 10), (893618, 1129485067, 9), (986319,
  1129215333, 3), (1023430, 1129109576, 1)]),
  ([], [(1495925, 1127865469, 4), (1529617, 1127783481, 2)]),
  ([], [(1588199, 1127642898, 31), (2000102, 1126720602, 5)]),
  ([], [(2119650, 1126473007, 30), (2132445, 1126447006, 29), (2482279, 1125771268, 8)]),
  ([], [(2953191, 1124958464, 11)]),
  ([], [(3428581, 1124234454, 14)]),
  ([], [(3980595, 1122918908, 13)])]

theorem right60_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 362, byValue 18⟩ (above 90 14 10) 5 (unitN 60) (unitS 60) (2^23) 19 14 14 [(0, 14)] []
  right60_0Cuts 0 8 = true :=
  by decide +kernel

theorem right60_0Table : hardAll false 60 (0) [] = true :=
  by decide +kernel

theorem right60_0Codes0 : codesOn false 60 (0) 0 24 right60_0Cuts = true :=
  by decide +kernel

theorem right60_0Codes : codes false 60 (0) right60_0Cuts = true :=
  codes_all (n := 24) right60_0Codes0 (by decide +kernel)

def right60_1Cuts : Marks := [([], [(4479207, 1121745152, 14)]),
  ([], []),
  ([(8, .cols .cell .cell)], [(5426914, 1119854132, 20)]),
  ([], [(6091789, 1118743002, 12)]),
  ([], [(6707304, 1117842345, 6)]),
  ([(32, .cols .cell .cell)], [(6987398, 1117467804, 21)]),
  ([], []),
  ([], [])]

theorem right60_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 362, byValue 18⟩ (above 90 14 10) 5 (unitN 60) (unitS 60) (2^23) 19 14 14 [(0, 13),
  (0, 14)] [7682105] right60_1Cuts 8 16 = true :=
  by decide +kernel

theorem right60_1Table : hardAll false 60 (0) [7682105] = true :=
  by decide +kernel

theorem right60_1Codes0 : codesOn false 60 (0) 0 5 right60_1Cuts = true :=
  by decide +kernel

theorem right60_1Codes : codes false 60 (0) right60_1Cuts = true :=
  codes_all (n := 5) right60_1Codes0 (by decide +kernel)

def right61_0Cuts : Marks := [([(26, .cols .cell .cell)], [(124988, 1115558904, 24), (231679, 1115157484, 17), (318546, 1114841472, 12)]),
  ([], [(549622, 1114045164, 30), (562268, 1114003353, 29), (655222, 1113701375, 24)]),
  ([], [(1104634, 1112364097, 28), (1147092, 1112247421, 25), (1176845, 1112166580, 24)]),
  ([], [(1701564, 1110856074, 24)]),
  ([], [(2125368, 1109937372, 30), (2522872, 1109170901, 6)]),
  ([], [(2744894, 1108777974, 24), (2976124, 1108392912, 10), (2998879, 1108356277, 8)]),
  ([], [(3502960, 1107597694, 10), (3558640, 1107519719, 6)]),
  ([], [(3695864, 1107332112, 30), (3829571, 1107014418, 22), (3939858, 1106731377, 15)])]

theorem right61_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 360, byValue 20⟩ (above 90 14 10) 5 (unitN 61) (unitS 61) (2^23) 19 14 14 [(0, 13),
  (0, 14)] [] right61_0Cuts 0 8 = true :=
  by decide +kernel

theorem right61_0Table : hardAll false 61 (0) [] = true :=
  by decide +kernel

theorem right61_0Codes0 : codesOn false 61 (0) 0 20 right61_0Cuts = true :=
  by decide +kernel

theorem right61_0Codes : codes false 61 (0) right61_0Cuts = true :=
  codes_all (n := 20) right61_0Codes0 (by decide +kernel)

def right61_1Cuts : Marks := [([], [(4253932, 1105965363, 28)]),
  ([], []),
  ([], [(5577585, 1103282526, 11)]),
  ([], [(6125293, 1102379980, 10)]),
  ([], [(6361472, 1102021278, 27)]),
  ([], [(7249490, 1100814028, 5)]),
  ([], []),
  ([], [(8046237, 1099892107, 20)])]

theorem right61_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 360, byValue 20⟩ (above 90 14 10) 5 (unitN 61) (unitS 61) (2^23) 19 14 14 [(0, 14)] []
  right61_1Cuts 8 16 = true :=
  by decide +kernel

theorem right61_1Table : hardAll false 61 (0) [] = true :=
  by decide +kernel

theorem right61_1Codes0 : codesOn false 61 (0) 0 6 right61_1Cuts = true :=
  by decide +kernel

theorem right61_1Codes : codes false 61 (0) right61_1Cuts = true :=
  codes_all (n := 6) right61_1Codes0 (by decide +kernel)

end AsIf.Trigamma
