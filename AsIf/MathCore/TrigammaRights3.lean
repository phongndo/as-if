import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from 2^-22 to 2^33, part 3, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def right46_0Cuts : Marks := [([], [(36848, 1367196678, 29), (46913, 1367157015, 29), (196052, 1366585555, 20), (324005, 1366118483, 12)]),
  ([], [(575902, 1365256727, 28), (685034, 1364905467, 22), (780781, 1364607562, 16), (796809, 1364558602, 15), (906711, 1364229676, 8), (930964,
  1364158651, 7), (1044721, 1363832797, 0)]),
  ([], [(1155877, 1363525580, 25)]),
  ([], [(1691683, 1362184482, 24), (2039780, 1361421775, 3)]),
  ([(18, .cols .cell .cell)], [(2268358, 1360961081, 21), (2393631, 1360720932, 13)]),
  ([], []),
  ([], []),
  ([], [])]

theorem right46_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 390, byValue 18⟩ (above 90 14 10) 5 (unitN 46) (unitS 46) (2^23) 19 14 14 [(0, 13),
  (0, 14)] [] right46_0Cuts 0 8 = true :=
  by decide +kernel

theorem right46_0Table : hardAll false 46 (0) [] = true :=
  by decide +kernel

theorem right46_0Codes0 : codesOn false 46 (0) 0 16 right46_0Cuts = true :=
  by decide +kernel

theorem right46_0Codes : codes false 46 (0) right46_0Cuts = true :=
  codes_all (n := 16) right46_0Codes0 (by decide +kernel)

def right46_1Cuts : Marks := [([], [(4286915, 1356873238, 26), (4416504, 1356577294, 18)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(6457454, 1352890182, 21)]),
  ([], [(7111047, 1352005744, 13)]),
  ([], []),
  ([], [(7941706, 1351031303, 27)])]

theorem right46_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 390, byValue 18⟩ (above 90 14 10) 5 (unitN 46) (unitS 46) (2^23) 19 14 14 [(0, 14)] []
  right46_1Cuts 8 16 = true :=
  by decide +kernel

theorem right46_1Table : hardAll false 46 (0) [] = true :=
  by decide +kernel

theorem right46_1Codes0 : codesOn false 46 (0) 0 5 right46_1Cuts = true :=
  by decide +kernel

theorem right46_1Codes : codes false 46 (0) right46_1Cuts = true :=
  codes_all (n := 5) right46_1Codes0 (by decide +kernel)

def right47_0Cuts : Marks := [([], [(11626, 1350519481, 31), (117474, 1350105682, 24), (227559, 1349691394, 18), (265238, 1349553214, 15), (327719, 1349328016, 11)]),
  ([], [(568691, 1348503174, 29), (591895, 1348427233, 27), (648212, 1348245347, 24)]),
  ([], []),
  ([], [(1987037, 1344755208, 6)]),
  ([], []),
  ([], [(2649535, 1343478313, 30)]),
  ([], []),
  ([], [(3848363, 1341168254, 21)])]

theorem right47_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 388, byValue 18⟩ (above 90 14 10) 5 (unitN 47) (unitS 47) (2^23) 19 14 14 [(0, 14)] []
  right47_0Cuts 0 8 = true :=
  by decide +kernel

theorem right47_0Table : hardAll false 47 (0) [] = true :=
  by decide +kernel

theorem right47_0Codes0 : codesOn false 47 (0) 0 11 right47_0Cuts = true :=
  by decide +kernel

theorem right47_0Codes : codes false 47 (0) right47_0Cuts = true :=
  codes_all (n := 11) right47_0Codes0 (by decide +kernel)

def right47_1Cuts : Marks := [([], [(4296320, 1340074239, 25), (4316708, 1340027181, 24), (4596652, 1339403300, 7)]),
  ([], [(4927634, 1338715836, 19), (5187755, 1338210467, 3)]),
  ([], [(5647020, 1337385836, 7)]),
  ([], []),
  ([], [(6469444, 1336095684, 21), (6582391, 1335934908, 14), (6793444, 1335644044, 1)]),
  ([], [(7077903, 1335270697, 15)]),
  ([], [(7498735, 1334754705, 22)]),
  ([(1, .cols .cell .cell)], [])]

theorem right47_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 388, byValue 18⟩ (above 90 14 10) 5 (unitN 47) (unitS 47) (2^23) 19 14 14 [(0, 13),
  (0, 14)] [] right47_1Cuts 8 16 = true :=
  by decide +kernel

theorem right47_1Table : hardAll false 47 (0) [] = true :=
  by decide +kernel

theorem right47_1Codes0 : codesOn false 47 (0) 0 11 right47_1Cuts = true :=
  by decide +kernel

theorem right47_1Codes : codes false 47 (0) right47_1Cuts = true :=
  codes_all (n := 11) right47_1Codes0 (by decide +kernel)

end AsIf.Trigamma
