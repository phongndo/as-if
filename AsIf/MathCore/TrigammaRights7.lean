import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from 2^-22 to 2^33, part 7, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def right54_0Cuts : Marks := [([], [(70577, 1232846618, 27), (140930, 1232575576, 23), (205700, 1232331907, 19), (342015, 1231836682, 11), (475509, 1231373679, 2)]),
  ([(2, .cols .cell .cell)], [(971696, 1229822908, 4), (1020725, 1229682849, 1), (1037358, 1229635829, 0)]),
  ([], [(1102004, 1229455426, 28), (1170242, 1229268956, 24), (1212674, 1229155005, 21), (1287353, 1228958081, 17)]),
  ([], [(1665477, 1228027427, 26)]),
  ([], [(2129521, 1227019618, 30), (2322975, 1226637641, 18), (2430897, 1226433395, 11), (2480922, 1226340778, 8)]),
  ([], [(2686444, 1225973350, 28), (2800264, 1225778520, 21)]),
  ([], [(3632263, 1224299822, 2)]),
  ([], [(3829688, 1223776032, 22), (3957417, 1223450459, 14)])]

theorem right54_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 374, byValue 18⟩ (above 90 14 10) 5 (unitN 54) (unitS 54) (2^23) 19 14 14 [(0, 13),
  (0, 14)] [] right54_0Cuts 0 8 = true :=
  by decide +kernel

theorem right54_0Table : hardAll false 54 (0) [] = true :=
  by decide +kernel

theorem right54_0Codes0 : codesOn false 54 (0) 0 22 right54_0Cuts = true :=
  by decide +kernel

theorem right54_0Codes : codes false 54 (0) right54_0Cuts = true :=
  codes_all (n := 22) right54_0Codes0 (by decide +kernel)

def right54_1Cuts : Marks := [([], [(4605472, 1221943837, 6)]),
  ([], [(4764590, 1221607541, 29)]),
  ([], [(5587591, 1220047523, 10), (5695228, 1219863464, 4)]),
  ([], [(5837180, 1219627084, 27)]),
  ([], []),
  ([], [(7263386, 1217597680, 4)]),
  ([], [(7513908, 1217296404, 21)]),
  ([], [])]

theorem right54_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 374, byValue 18⟩ (above 90 14 10) 5 (unitN 54) (unitS 54) (2^23) 19 14 14 [(0, 14)]
  [5237627] right54_1Cuts 8 16 = true :=
  by decide +kernel

theorem right54_1Table : hardAll false 54 (0) [5237627] = true :=
  by decide +kernel

theorem right54_1Codes0 : codesOn false 54 (0) 0 7 right54_1Cuts = true :=
  by decide +kernel

theorem right54_1Codes : codes false 54 (0) right54_1Cuts = true :=
  codes_all (n := 7) right54_1Codes0 (by decide +kernel)

def right55_0Cuts : Marks := [([(32, .cols (.cols (.cols (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell) .cell) .cell) .cell) .cell)], [(15640, 1216285879,
  31), (53916, 1216134662, 28), (63893, 1216095583, 28), (147398, 1215773857, 23), (361075, 1214992139, 9), (363777, 1214982619, 9), (390989,
  1214887231, 8), (475762, 1214595684, 2)]),
  ([], [(913611, 1213214573, 8), (944523, 1213124347, 6)]),
  ([], [(1177574, 1212472020, 24), (1260393, 1212251508, 19)]),
  ([], [(1970091, 1210573496, 7)]),
  ([], [(2132586, 1210236265, 29)]),
  ([], [(2816526, 1208974030, 20)]),
  ([], []),
  ([], [(3890551, 1206842570, 18), (4096500, 1206330190, 5)])]

theorem right55_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 372, byValue 18⟩ (above 90 14 10) 5 (unitN 55) (unitS 55) (2^23) 19 14 14 [(0, 6), (0,
  7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [] right55_0Cuts 0 8 = true :=
  by decide +kernel

theorem right55_0Table : hardAll false 55 (0) [] = true :=
  by decide +kernel

theorem right55_0Codes0 : codesOn false 55 (0) 0 17 right55_0Cuts = true :=
  by decide +kernel

theorem right55_0Codes : codes false 55 (0) right55_0Cuts = true :=
  codes_all (n := 17) right55_0Codes0 (by decide +kernel)

def right55_1Cuts : Marks := [([], [(4348282, 1205737234, 22)]),
  ([], [(4790063, 1204777772, 27), (5153390, 1204058048, 5)]),
  ([], []),
  ([], []),
  ([], [(6633294, 1201646115, 11)]),
  ([], [(7038391, 1201103804, 18)]),
  ([], [(7362309, 1200699938, 30)]),
  ([], [(8043375, 1199927342, 21)])]

theorem right55_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 372, byValue 18⟩ (above 90 14 10) 5 (unitN 55) (unitS 55) (2^23) 19 14 14 [(0, 14)] []
  right55_1Cuts 8 16 = true :=
  by decide +kernel

theorem right55_1Table : hardAll false 55 (0) [] = true :=
  by decide +kernel

theorem right55_1Codes0 : codesOn false 55 (0) 0 7 right55_1Cuts = true :=
  by decide +kernel

theorem right55_1Codes : codes false 55 (0) right55_1Cuts = true :=
  codes_all (n := 7) right55_1Codes0 (by decide +kernel)

end AsIf.Trigamma
