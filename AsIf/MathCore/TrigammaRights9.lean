import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from 2^-22 to 2^33, part 9, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def right58_0Cuts : Marks := [([], [(486783, 1164233220, 2)]),
  ([], [(958507, 1162758641, 5), (969176, 1162727845, 4), (974028, 1162713876, 4)]),
  ([], [(1056648, 1162479289, 31), (1535364, 1161233357, 2)]),
  ([], [(1606807, 1161062604, 29), (1634104, 1160998325, 28), (1793098, 1160634143, 18), (1822540, 1160568565, 16)]),
  ([], [(2099476, 1159978506, 31), (2343216, 1159496521, 16), (2507368, 1159189983, 6)]),
  ([], []),
  ([], []),
  ([], [])]

theorem right58_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 366, byValue 18⟩ (above 90 14 10) 5 (unitN 58) (unitS 58) (2^23) 19 14 14 [(0, 14)] []
  right58_0Cuts 0 8 = true :=
  by decide +kernel

theorem right58_0Table : hardAll false 58 (0) [] = true :=
  by decide +kernel

theorem right58_0Codes0 : codesOn false 58 (0) 0 13 right58_0Cuts = true :=
  by decide +kernel

theorem right58_0Codes : codes false 58 (0) right58_0Cuts = true :=
  codes_all (n := 13) right58_0Codes0 (by decide +kernel)

def right58_1Cuts : Marks := [([], [(4458333, 1155170102, 15)]),
  ([], [(4977236, 1154080812, 16)]),
  ([], []),
  ([], [(5992108, 1152281093, 18), (6038546, 1152207709, 15)]),
  ([], []),
  ([], [(6923936, 1150933751, 25)]),
  ([], [(7360987, 1150382598, 30)]),
  ([], [])]

theorem right58_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 366, byValue 18⟩ (above 90 14 10) 5 (unitN 58) (unitS 58) (2^23) 19 14 14 [(0, 14)] []
  right58_1Cuts 8 16 = true :=
  by decide +kernel

theorem right58_1Table : hardAll false 58 (0) [] = true :=
  by decide +kernel

theorem right58_1Codes0 : codesOn false 58 (0) 0 6 right58_1Cuts = true :=
  by decide +kernel

theorem right58_1Codes : codes false 58 (0) right58_1Cuts = true :=
  codes_all (n := 6) right58_1Codes0 (by decide +kernel)

def right59_0Cuts : Marks := [([(31, .cols .cell .cell)], [(71371, 1148983174, 27), (110176, 1148832880, 25), (158837, 1148647296, 22), (242441, 1148335746, 17), (281654,
  1148192714, 14), (402786, 1147762900, 7), (457785, 1147573550, 4)]),
  ([], [(568184, 1147203940, 29), (696485, 1146791211, 21)]),
  ([], [(1263292, 1145160523, 18), (1396666, 1144817397, 10), (1404713, 1144797141, 10)]),
  ([], [(1719384, 1144042618, 23), (2033528, 1143356494, 3)]),
  ([], [(2155827, 1143105815, 28), (2230457, 1142957081, 23)]),
  ([(17, .cols .cell (.cols .cell .cell))], []),
  ([(10, .cols .cell .cell)], [(3165678, 1141330710, 30), (3633518, 1140460852, 2), (3635750, 1140454788, 2)]),
  ([], [])]

theorem right59_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 364, byValue 18⟩ (above 90 14 10) 5 (unitN 59) (unitS 59) (2^23) 19 14 14 [(0, 12),
  (0, 13), (0, 14)] [] right59_0Cuts 0 8 = true :=
  by decide +kernel

theorem right59_0Table : hardAll false 59 (0) [] = true :=
  by decide +kernel

theorem right59_0Codes0 : codesOn false 59 (0) 0 19 right59_0Cuts = true :=
  by decide +kernel

theorem right59_0Codes : codes false 59 (0) right59_0Cuts = true :=
  codes_all (n := 19) right59_0Codes0 (by decide +kernel)

def right59_1Cuts : Marks := [([(5, .cols .cell .cell)], []),
  ([(28, .cols .cell .cell)], []),
  ([], [(5448621, 1136455518, 19)]),
  ([], [(6280799, 1135095840, 0)]),
  ([], []),
  ([], [(7130400, 1133927115, 12)]),
  ([], []),
  ([], [])]

theorem right59_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 364, byValue 18⟩ (above 90 14 10) 5 (unitN 59) (unitS 59) (2^23) 19 14 14 [(0, 13),
  (0, 14)] [] right59_1Cuts 8 16 = true :=
  by decide +kernel

theorem right59_1Table : hardAll false 59 (0) [] = true :=
  by decide +kernel

theorem right59_1Codes0 : codesOn false 59 (0) 0 3 right59_1Cuts = true :=
  by decide +kernel

theorem right59_1Codes : codes false 59 (0) right59_1Cuts = true :=
  codes_all (n := 3) right59_1Codes0 (by decide +kernel)

end AsIf.Trigamma
