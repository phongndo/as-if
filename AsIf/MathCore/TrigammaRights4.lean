import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from 2^-22 to 2^33, part 4, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def right48_0Cuts : Marks := [([(31, .cell)], [(117810, 1333327177, 24), (349319, 1332474069, 10), (404306, 1332281280, 7), (427473, 1332201133, 5), (484113, 1332007822, 2)]),
  ([], [(658498, 1331435278, 23), (815466, 1330947500, 14)]),
  ([], [(1477454, 1329140094, 5), (1485778, 1329119654, 5)]),
  ([], [(1743925, 1328510550, 21)]),
  ([], [(2465443, 1327032570, 9)]),
  ([], []),
  ([], []),
  ([], [(3759409, 1324622809, 26)])]

theorem right48_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 386, byValue 18⟩ (above 90 14 10) 5 (unitN 48) (unitS 48) (2^23) 19 14 14 [(0, 14)] []
  right48_0Cuts 0 8 = true :=
  by decide +kernel

theorem right48_0Table : hardAll false 48 (0) [] = true :=
  by decide +kernel

theorem right48_0Codes0 : codesOn false 48 (0) 0 12 right48_0Cuts = true :=
  by decide +kernel

theorem right48_0Codes : codes false 48 (0) right48_0Cuts = true :=
  codes_all (n := 12) right48_0Codes0 (by decide +kernel)

def right48_1Cuts : Marks := [([], [(4455898, 1322934669, 16)]),
  ([], [(4770668, 1322258180, 28), (4937363, 1321919184, 18), (5042211, 1321712398, 12), (5097104, 1321606054, 8)]),
  ([], [(5288057, 1321246042, 29), (5384412, 1321070039, 23)]),
  ([], [(5854763, 1320261538, 26)]),
  ([], []),
  ([], [(7244774, 1318283886, 5), (7290824, 1318227221, 3)]),
  ([], [(7405564, 1318088182, 28)]),
  ([], [])]

theorem right48_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 386, byValue 18⟩ (above 90 14 10) 5 (unitN 48) (unitS 48) (2^23) 19 14 14 [(0, 14)] []
  right48_1Cuts 8 16 = true :=
  by decide +kernel

theorem right48_1Table : hardAll false 48 (0) [] = true :=
  by decide +kernel

theorem right48_1Codes0 : codesOn false 48 (0) 0 11 right48_1Cuts = true :=
  by decide +kernel

theorem right48_1Codes : codes false 48 (0) right48_1Cuts = true :=
  codes_all (n := 11) right48_1Codes0 (by decide +kernel)

def right49_0Cuts : Marks := [([(31, .cell), (32, .cols .cell .cell)], [(48644, 1316818559, 29), (53797, 1316798320, 28), (77268, 1316706603, 27), (84619, 1316678034, 26),
  (102321, 1316609541, 25), (351759, 1315688220, 10), (481883, 1315238148, 2)]),
  ([], [(568425, 1314949616, 29), (582491, 1314903506, 28), (597411, 1314854834, 27), (756266, 1314351299, 17), (1001867, 1313622513, 2)]),
  ([], [(1117929, 1313297603, 27), (1248608, 1312945731, 19), (1343137, 1312699986, 14), (1369265, 1312633318, 12), (1397514, 1312561838, 10)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3337614, 1308820093, 20), (3522280, 1308489007, 9)]),
  ([], [(3852726, 1307602584, 20), (4163978, 1306830858, 1)])]

theorem right49_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 384, byValue 18⟩ (above 90 14 10) 5 (unitN 49) (unitS 49) (2^23) 19 14 14 [(0, 13),
  (0, 14)] [] right49_0Cuts 0 8 = true :=
  by decide +kernel

theorem right49_0Table : hardAll false 49 (0) [] = true :=
  by decide +kernel

theorem right49_0Codes0 : codesOn false 49 (0) 0 21 right49_0Cuts = true :=
  by decide +kernel

theorem right49_0Codes : codes false 49 (0) right49_0Cuts = true :=
  codes_all (n := 21) right49_0Codes0 (by decide +kernel)

def right49_1Cuts : Marks := [([], [(4262116, 1306599263, 27)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(6617470, 1302331281, 12)]),
  ([], [(7018594, 1301792404, 19)]),
  ([], [(7663298, 1301009451, 12), (7778364, 1300879470, 5)]),
  ([], [(7878804, 1300768259, 31)])]

theorem right49_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 384, byValue 18⟩ (above 90 14 10) 5 (unitN 49) (unitS 49) (2^23) 19 14 14 [(0, 14)] []
  right49_1Cuts 8 16 = true :=
  by decide +kernel

theorem right49_1Table : hardAll false 49 (0) [] = true :=
  by decide +kernel

theorem right49_1Codes0 : codesOn false 49 (0) 0 6 right49_1Cuts = true :=
  by decide +kernel

theorem right49_1Codes : codes false 49 (0) right49_1Cuts = true :=
  codes_all (n := 6) right49_1Codes0 (by decide +kernel)

end AsIf.Trigamma
