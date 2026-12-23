import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from 2^-22 to 2^33, part 11, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def right62_0Cuts : Marks := [([(11, .cols .cell .cell)], [(108752, 1099319798, 25), (118493, 1099300887, 24), (315617, 1098931593, 12), (403696, 1098641325, 7), (436598,
  1098526333, 5), (437004, 1098524922, 5), (519195, 1098243202, 0)]),
  ([], [(645608, 1097824675, 24), (710448, 1097616675, 20), (848948, 1097186811, 12)]),
  ([], [(1088469, 1096486952, 29), (1252980, 1096035860, 19), (1273683, 1095980700, 18)]),
  ([], [(1636026, 1095069311, 28), (2074231, 1094089621, 1)]),
  ([], [(2595809, 1093070976, 1)]),
  ([], [(2634424, 1093001174, 31)]),
  ([], []),
  ([], [(4143564, 1090750824, 3)])]

theorem right62_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 358, byValue 26⟩ (above 90 14 10) 5 (unitN 62) (unitS 62) (2^23) 19 14 14 [(0, 13),
  (0, 14)] [] right62_0Cuts 0 8 = true :=
  by decide +kernel

theorem right62_0Table : hardAll false 62 (0) [] = true :=
  by decide +kernel

theorem right62_0Codes0 : codesOn false 62 (0) 0 18 right62_0Cuts = true :=
  by decide +kernel

theorem right62_0Codes : codes false 62 (0) right62_0Cuts = true :=
  codes_all (n := 18) right62_0Codes0 (by decide +kernel)

def right62_1Cuts : Marks := [([], []),
  ([], [(4833581, 1089410441, 24)]),
  ([], [(5245935, 1088580386, 31), (5294106, 1088488172, 28), (5409297, 1088271471, 21), (5460297, 1088177209, 18), (5759503, 1087644074, 0)]),
  ([], [(5843858, 1087499659, 27), (5900821, 1087403545, 23)]),
  ([], [(6348576, 1086685448, 28), (6447652, 1086535041, 22)]),
  ([], []),
  ([], [(7614766, 1084962615, 15), (7704911, 1084854776, 9)]),
  ([], [(7876320, 1084654485, 31), (7882338, 1084647564, 30), (8339520, 1084142705, 2)])]

theorem right62_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 358, byValue 26⟩ (above 90 14 10) 5 (unitN 62) (unitS 62) (2^23) 19 14 14 [(0, 14)] []
  right62_1Cuts 8 16 = true :=
  by decide +kernel

theorem right62_1Table : hardAll false 62 (0) [] = true :=
  by decide +kernel

theorem right62_1Codes0 : codesOn false 62 (0) 0 15 right62_1Cuts = true :=
  by decide +kernel

theorem right62_1Codes : codes false 62 (0) right62_1Cuts = true :=
  codes_all (n := 15) right62_1Codes0 (by decide +kernel)

def right63_0Cuts : Marks := [([], [(300601, 1083489815, 13), (332956, 1083428669, 11), (454168, 1083205306, 4)]),
  ([], [(552405, 1083030654, 30), (805856, 1082604635, 14), (895018, 1082462666, 9), (966338, 1082351895, 5)]),
  ([(28, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(1342344, 1081481454, 14), (1466877, 1081145882, 6), (1486322, 1081094575, 5)]),
  ([], [(1715933, 1080509924, 23), (1729467, 1080476641, 22), (2038611, 1079749645, 3), (2071988, 1079674796, 1)]),
  ([], []),
  ([], [(2804704, 1078188363, 20), (2859469, 1078088165, 17), (2975563, 1077880260, 10)]),
  ([], [(3220987, 1077459924, 27), (3478150, 1077045539, 11)]),
  ([], [(3893622, 1076426972, 18)])]

theorem right63_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 356, byValue 33⟩ (above 90 14 10) 5 (unitN 63) (unitS 63) (2^23) 19 14 14 [(0, 11),
  (0, 12), (0, 13), (0, 14)] [] right63_0Cuts 0 8 = true :=
  by decide +kernel

theorem right63_0Table : hardAll false 63 (0) [] = true :=
  by decide +kernel

theorem right63_0Codes0 : codesOn false 63 (0) 0 20 right63_0Cuts = true :=
  by decide +kernel

theorem right63_0Codes : codes false 63 (0) right63_0Cuts = true :=
  codes_all (n := 20) right63_0Codes0 (by decide +kernel)

def right63_1Cuts : Marks := [([], [(4271373, 1075913332, 27)]),
  ([], [(4992882, 1075042711, 15)]),
  ([], [(5482713, 1074522201, 17), (5671358, 1074335021, 5), (5737122, 1074271387, 1)]),
  ([], [(6153188, 1073887035, 8)]),
  ([], [(6681997, 1073138413, 8), (6712911, 1073088801, 6), (6733469, 1073055964, 5)]),
  ([], [(7025625, 1072602177, 19), (7328557, 1072155807, 0)]),
  ([], []),
  ([], [(7934156, 1071330293, 27), (8264430, 1070914090, 7), (8362355, 1070794940, 1)])]

theorem right63_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 356, byValue 33⟩ (above 90 14 10) 5 (unitN 63) (unitS 63) (2^23) 19 14 14 [(0, 14)] []
  right63_1Cuts 8 16 = true :=
  by decide +kernel

theorem right63_1Table : hardAll false 63 (0) [] = true :=
  by decide +kernel

theorem right63_1Codes0 : codesOn false 63 (0) 0 14 right63_1Cuts = true :=
  by decide +kernel

theorem right63_1Codes : codes false 63 (0) right63_1Cuts = true :=
  codes_all (n := 14) right63_1Codes0 (by decide +kernel)

end AsIf.Trigamma
