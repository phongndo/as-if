import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from 2^-22 to 2^33, part 12, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def right64_0Cuts : Marks := [([], [(28692, 1070694653, 30), (77093, 1070580248, 27), (91967, 1070545445, 26), (160251, 1070387757, 22)]),
  ([], [(849235, 1068968710, 12), (904931, 1068866170, 8), (1000631, 1068693750, 2)]),
  ([], [(1145246, 1068441899, 26), (1346063, 1068108536, 13), (1364721, 1068078485, 12), (1391575, 1068035497, 11), (1522827, 1067829810, 3)]),
  ([], []),
  ([], [(2321070, 1066719326, 18), (2331440, 1066706313, 17), (2586239, 1066396623, 2)]),
  ([], [(2663129, 1066306807, 29), (3029312, 1065900460, 7)]),
  ([], [(3489852, 1065434908, 10), (3576818, 1065351083, 5), (3639786, 1065233158, 1)]),
  ([(16, .cols .cell .cell)], [(3860953, 1064831234, 20)])]

theorem right64_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 48⟩ (above 90 14 9) 5 (unitN 64) (unitS 64) (2^23) 19 14 14 [(0, 13), (0,
  14)] [3693604] right64_0Cuts 0 8 = true :=
  by decide +kernel

theorem right64_0Table : hardAll false 64 (0) [3693604] = true :=
  by decide +kernel

theorem right64_0Codes0 : codesOn false 64 (0) 0 21 right64_0Cuts = true :=
  by decide +kernel

theorem right64_0Codes : codes false 64 (0) right64_0Cuts = true :=
  codes_all (n := 21) right64_0Codes0 (by decide +kernel)

def right64_1Cuts : Marks := [([], [(4231143, 1064198541, 29), (4244685, 1064176292, 28), (4392524, 1063937285, 19), (4477952, 1063802354, 14), (4544274, 1063699162, 10)]),
  ([], [(4846054, 1063246105, 24), (4878935, 1063198315, 22), (5141361, 1062827384, 6), (5216172, 1062724941, 1)]),
  ([], [(5455688, 1062406307, 19)]),
  ([], [(5815643, 1061952698, 29), (5942055, 1061800147, 21), (5968642, 1061768491, 19)]),
  ([], [(6297989, 1061388164, 31), (6422855, 1061249468, 23)]),
  ([], [(6964863, 1060679720, 22), (7144021, 1060502181, 11), (7336686, 1060316820, 0)]),
  ([], [(7365835, 1060289263, 30), (7390696, 1060265859, 28), (7466182, 1060195352, 24), (7479704, 1060182808, 23), (7635159, 1060040478, 13)]),
  ([], [(7927888, 1059781488, 28)])]

theorem right64_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 48⟩ (above 90 14 9) 5 (unitN 64) (unitS 64) (2^23) 19 14 14 [(0, 14)]
  [4304659] right64_1Cuts 8 16 = true :=
  by decide +kernel

theorem right64_1Table : hardAll false 64 (0) [4304659] = true :=
  by decide +kernel

theorem right64_1Codes0 : codesOn false 64 (0) 0 24 right64_1Cuts = true :=
  by decide +kernel

theorem right64_1Codes : codes false 64 (0) right64_1Cuts = true :=
  codes_all (n := 24) right64_1Codes0 (by decide +kernel)

def right65_0Cuts : Marks := [([], [(70590, 1059283254, 27), (91682, 1059249953, 26), (325312, 1058894166, 12), (382662, 1058810344, 8)]),
  ([], [(613984, 1058485351, 26), (621603, 1058474991, 26)]),
  ([], [(1094290, 1057871212, 29), (1273117, 1057661212, 18)]),
  ([], [(1744587, 1057149760, 21), (2002191, 1056822456, 5)]),
  ([], []),
  ([], [(2715508, 1055548985, 26), (2728168, 1055528118, 25), (2989349, 1055109741, 9), (2995924, 1055099498, 9), (3056502, 1055005783, 5)]),
  ([(23, .cols .cell .cell)], [(3234596, 1054736880, 26), (3294103, 1054649166, 22), (3306807, 1054630575, 22), (3306820, 1054630556, 22), (3466638,
  1054400646, 12)]),
  ([], [(3692287, 1054088077, 30), (3818312, 1053919348, 22), (4044225, 1053626805, 9), (4112836, 1053540381, 4)])]

theorem right65_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 48⟩ (above 90 14 8) 5 (unitN 65) (unitS 65) (2^23) 19 14 14 [(0, 13), (0,
  14)] [2806464, 2887821] right65_0Cuts 0 8 = true :=
  by decide +kernel

theorem right65_0Table : hardAll false 65 (0) [2806464, 2887821] = true :=
  by decide +kernel

theorem right65_0Codes0 : codesOn false 65 (0) 0 24 right65_0Cuts = true :=
  by decide +kernel

theorem right65_0Codes : codes false 65 (0) right65_0Cuts = true :=
  codes_all (n := 24) right65_0Codes0 (by decide +kernel)

def right65_1Cuts : Marks := [([], [(4486711, 1053088116, 14), (4490593, 1053083579, 13), (4499092, 1053073656, 13)]),
  ([], [(4766600, 1052768901, 29), (4796125, 1052736137, 27), (5134596, 1052372258, 6), (5188597, 1052316128, 3), (5226451, 1052277086, 1)]),
  ([], [(5365622, 1052135663, 24), (5550353, 1051952930, 13), (5581819, 1051922355, 11)]),
  ([], []),
  ([], [(6292227, 1051271692, 31)]),
  ([], [(6994751, 1050695027, 21), (7100336, 1050613466, 14), (7137127, 1050585342, 12), (7181258, 1050551803, 9)]),
  ([], []),
  ([], [])]

theorem right65_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 48⟩ (above 90 14 8) 5 (unitN 65) (unitS 65) (2^23) 19 14 14 [(0, 14)]
  [4272787] right65_1Cuts 8 16 = true :=
  by decide +kernel

theorem right65_1Table : hardAll false 65 (0) [4272787] = true :=
  by decide +kernel

theorem right65_1Codes0 : codesOn false 65 (0) 0 16 right65_1Cuts = true :=
  by decide +kernel

theorem right65_1Codes : codes false 65 (0) right65_1Cuts = true :=
  codes_all (n := 16) right65_1Codes0 (by decide +kernel)

end AsIf.Trigamma
