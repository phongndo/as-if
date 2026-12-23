import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from 2^-22 to 2^33, part 13, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def right66_0Cuts : Marks := [([], [(45194, 1049653380, 29), (92766, 1049593565, 26), (122612, 1049556420, 24), (307885, 1049332208, 13), (424150, 1049196876, 6)]),
  ([], [(638550, 1048957485, 25), (671714, 1048921581, 23), (938938, 1048642613, 6), (975160, 1048606159, 4), (1040539, 1048506290, 0)]),
  ([], [(1253531, 1048096209, 19), (1327358, 1047958706, 14), (1433453, 1047765098, 8), (1467269, 1047704357, 6), (1495985, 1047653135, 4)]),
  ([], []),
  ([], [(2206020, 1046483459, 25), (2229980, 1046446981, 23), (2294587, 1046349511, 19)]),
  ([], [(2690462, 1045779391, 27), (2799022, 1045630746, 21), (2954091, 1045423800, 11), (3115063, 1045215406, 1)]),
  ([], [(3255665, 1045038514, 25), (3440880, 1044812471, 13)]),
  ([], [(3800484, 1044394871, 24), (3814772, 1044378829, 23), (4192485, 1043969071, 0)])]

theorem right66_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 48⟩ (above 90 14 6) 5 (unitN 66) (unitS 66) (2^23) 19 14 14 [(0, 14)] []
  right66_0Cuts 0 8 = true :=
  by decide +kernel

theorem right66_0Table : hardAll false 66 (0) [] = true :=
  by decide +kernel

theorem right66_0Codes0 : codesOn false 66 (0) 0 27 right66_0Cuts = true :=
  by decide +kernel

theorem right66_0Codes : codes false 66 (0) right66_0Cuts = true :=
  codes_all (n := 27) right66_0Codes0 (by decide +kernel)

def right66_1Cuts : Marks := [([], []),
  ([], []),
  ([], [(5438597, 1042787798, 20)]),
  ([], [(5819532, 1042471040, 28), (5995586, 1042330723, 18), (6013173, 1042316907, 16), (6120470, 1042233400, 10), (6188955, 1042180789, 6), (6255952,
  1042129830, 2)]),
  ([], [(6556775, 1041907041, 15), (6797900, 1041735272, 1)]),
  ([], [(6833542, 1041710374, 30), (6849168, 1041699498, 29), (7066233, 1041550845, 16), (7206918, 1041456856, 8), (7315230, 1041385718, 1)]),
  ([], [(7415365, 1041320875, 27), (7462961, 1041290360, 24), (7477029, 1041281377, 23), (7756425, 1041106442, 6), (7765671, 1041100764, 6)]),
  ([], [(8165050, 1040861895, 13)])]

theorem right66_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 48⟩ (above 90 14 6) 5 (unitN 66) (unitS 66) (2^23) 19 14 14 [(0, 14)]
  [5282461, 6213074, 7192823] right66_1Cuts 8 16 = true :=
  by decide +kernel

theorem right66_1Table : hardAll false 66 (0) [5282461, 6213074, 7192823] = true :=
  by decide +kernel

theorem right66_1Codes0 : codesOn false 66 (0) 0 20 right66_1Cuts = true :=
  by decide +kernel

theorem right66_1Codes : codes false 66 (0) right66_1Cuts = true :=
  codes_all (n := 20) right66_1Codes0 (by decide +kernel)

def right67_0Cuts : Marks := [([], [(188646, 1040524750, 20), (257557, 1040450918, 16), (275638, 1040431752, 15)]),
  ([], [(670930, 1039878517, 23), (681280, 1039858621, 22), (825999, 1039585371, 13), (887844, 1039471345, 9), (991908, 1039283059, 3)]),
  ([], [(1182843, 1038948823, 23), (1266522, 1038806732, 18), (1382975, 1038613255, 11), (1554989, 1038336194, 1)]),
  ([], [(2043533, 1037601609, 3)]),
  ([], [(2231317, 1037338117, 23), (2277721, 1037274505, 20), (2448759, 1037044967, 10), (2549733, 1036912988, 4), (2554109, 1036907326, 4)]),
  ([], [(2834530, 1036554131, 18), (2836633, 1036551553, 18), (2940474, 1036425454, 12)]),
  ([], [(3326315, 1035977366, 20)]),
  ([], [(3829099, 1035437748, 22), (4032130, 1035232746, 9)])]

theorem right67_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 48⟩ (above 90 14 2) 5 (unitN 67) (unitS 67) (2^23) 19 14 14 [(0, 14)]
  [1823485, 2240191, 3771801, 3976062] right67_0Cuts 0 8 = true :=
  by decide +kernel

theorem right67_0Table : hardAll false 67 (0) [1823485, 2240191, 3771801, 3976062] = true :=
  by decide +kernel

theorem right67_0Codes0 : codesOn false 67 (0) 0 24 right67_0Cuts = true :=
  by decide +kernel

theorem right67_0Codes : codes false 67 (0) right67_0Cuts = true :=
  codes_all (n := 24) right67_0Codes0 (by decide +kernel)

def right67_1Cuts : Marks := [([], [(4534829, 1034754004, 11), (4620754, 1034676025, 5)]),
  ([], [(4926222, 1034407274, 19)]),
  ([], [(5333177, 1034068531, 26), (5343817, 1034059955, 25), (5347165, 1034057258, 25)]),
  ([], [(5768158, 1033728788, 31), (5933491, 1033605264, 21), (5969828, 1033578511, 19), (6102475, 1033482029, 11)]),
  ([], [(6588200, 1033143832, 13), (6675041, 1033085746, 8)]),
  ([], [(7333882, 1032666649, 0)]),
  ([], [(7851300, 1032362121, 0)]),
  ([], [])]

theorem right67_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 48⟩ (above 90 14 2) 5 (unitN 67) (unitS 67) (2^23) 19 14 14 [(0, 14)]
  [7317007] right67_1Cuts 8 16 = true :=
  by decide +kernel

theorem right67_1Table : hardAll false 67 (0) [7317007] = true :=
  by decide +kernel

theorem right67_1Codes0 : codesOn false 67 (0) 0 14 right67_1Cuts = true :=
  by decide +kernel

theorem right67_1Codes : codes false 67 (0) right67_1Cuts = true :=
  codes_all (n := 14) right67_1Codes0 (by decide +kernel)

end AsIf.Trigamma
