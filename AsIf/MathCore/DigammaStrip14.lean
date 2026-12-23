import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades left59, left60, left61, left62. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def left59_0Hard : List Nat := []

def left59_0Cuts : Marks := [([], [(37368, 1106891515, 29), (63586, 1106839616, 28), (80132, 1106807028, 27), (106477, 1106755401, 25), (114011, 1106740696, 25), (167817,
  1106636429, 21), (227332, 1106522612, 18), (241239, 1106496241, 17), (256103, 1106468150, 16), (345615, 1106301003, 10), (383900, 1106230551, 8),
  (390108, 1106219186, 8), (404739, 1106192461, 7), (423527, 1106158274, 6), (512494, 1105998345, 0), (518283, 1105988049, 0)]),
  ([], [(529632, 1105967903, 31), (595265, 1105852391, 27), (625422, 1105799880, 25), (712532, 1105650147, 20), (807285, 1105490491, 14), (845644,
  1105426786, 12), (870511, 1105385770, 10), (886898, 1105358861, 9), (909075, 1105322596, 8), (1026729, 1105133048, 1), (1046703, 1105101336, 0)])]

theorem left59_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 359, fromSum⟩ .left 14 5 8 3 59 19 14 14 [(0, 14)] left59_0Hard left59_0Cuts 0 2 = true
  := by decide +kernel

theorem left59_0Table : hardAll true 59 0 left59_0Hard = true := by decide +kernel

theorem left59_0Codes : codes true 59 0 left59_0Cuts = true := by decide +kernel

def left59_1Hard : List Nat := []

def left59_1Cuts : Marks := [([], [(1118516, 1104988423, 27), (1118698, 1104988139, 27), (1136883, 1104959817, 26), (1139231, 1104956168, 26), (1274044, 1104749625, 18),
  (1315133, 1104687812, 15), (1395244, 1104568784, 10), (1405851, 1104553170, 10), (1425282, 1104524655, 9), (1453394, 1104483597, 7), (1460885,
  1104472696, 6), (1467740, 1104462736, 6), (1508125, 1104404332, 3), (1509577, 1104402241, 3)]),
  ([(31, .cols .cell .cell)], [(1590490, 1104286679, 30), (1590538, 1104286611, 30), (1597874, 1104276226, 30), (1617910, 1104247940, 29), (1805611,
  1103988337, 17), (1829416, 1103956093, 16), (1916011, 1103840053, 11), (2039456, 1103677957, 3), (2060305, 1103650957, 2), (2096094, 1103604858,
  0)])]

theorem left59_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 359, fromSum⟩ .left 14 5 8 3 59 19 14 14 [(0, 13), (0, 14)] left59_1Hard left59_1Cuts 2
  4 = true := by decide +kernel

theorem left59_1Table : hardAll true 59 0 left59_1Hard = true := by decide +kernel

theorem left59_1Codes : codes true 59 0 left59_1Cuts = true := by decide +kernel

def left59_2Hard : List Nat := []

def left59_2Cuts : Marks := [([], [(2169337, 1103511489, 27), (2194531, 1103479671, 26), (2275013, 1103379030, 21), (2287193, 1103363931, 20), (2339898, 1103298988, 17),
  (2370468, 1103261611, 15), (2402434, 1103222753, 13), (2409721, 1103213927, 12), (2494093, 1103112595, 7), (2500127, 1103105408, 7), (2527966,
  1103072352, 5)]),
  ([], [(2677297, 1102897867, 28), (2742585, 1102823048, 24), (2769963, 1102791933, 22), (2776479, 1102784549, 22), (2990203, 1102547060, 9), (2999104,
  1102537362, 8), (3039021, 1102494057, 6), (3079883, 1102450037, 4), (3081602, 1102448191, 3), (3098410, 1102430181, 2), (3125583, 1102401173, 1)])]

theorem left59_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 359, fromSum⟩ .left 14 5 8 3 59 19 14 14 [(0, 14)] left59_2Hard left59_2Cuts 4 6 = true
  := by decide +kernel

theorem left59_2Table : hardAll true 59 0 left59_2Hard = true := by decide +kernel

theorem left59_2Codes : codes true 59 0 left59_2Cuts = true := by decide +kernel

def left59_3Hard : List Nat := []

def left59_3Cuts : Marks := [([], [(3241062, 1102279408, 26), (3262789, 1102256766, 24), (3340126, 1102176854, 20), (3437519, 1102077701, 14), (3437725, 1102077493, 14),
  (3457590, 1102057469, 12), (3465763, 1102049249, 12), (3493128, 1102021812, 10), (3555294, 1101959949, 7), (3623482, 1101892825, 2), (3644048,
  1101872729, 1)]),
  ([], [(3685737, 1101832202, 31), (3686600, 1101831367, 30), (3729298, 1101790152, 28), (3738861, 1101780962, 27), (3751409, 1101768924, 27), (3765061,
  1101755855, 26), (3783333, 1101738409, 25), (3784446, 1101737348, 25), (3794800, 1101727486, 24), (3851002, 1101674251, 20), (3881648, 1101645426,
  19), (3973160, 1101560203, 13), (3974798, 1101558688, 13), (3997580, 1101537672, 12), (4033791, 1101504426, 9), (4044711, 1101494439, 9), (4049785,
  1101489804, 8), (4090860, 1101452421, 6), (4094168, 1101449421, 6), (4193216, 1101360323, 0), (4193746, 1101359849, 0)])]

theorem left59_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 359, fromSum⟩ .left 14 5 8 3 59 19 14 14 [(0, 14)] left59_3Hard left59_3Cuts 6 8 = true
  := by decide +kernel

theorem left59_3Table : hardAll true 59 0 left59_3Hard = true := by decide +kernel

theorem left59_3Codes : codes true 59 0 left59_3Cuts = true := by decide +kernel

def left59_4Hard : List Nat := []

def left59_4Cuts : Marks := [([], [(4257177, 1101303525, 28), (4456252, 1101130353, 16), (4500667, 1101092445, 13), (4514491, 1101080698, 12), (4545969, 1101054046, 10)]),
  ([], [(4776064, 1100863074, 28), (4808158, 1100836964, 26), (4928580, 1100740113, 19), (5011870, 1100674138, 14), (5140742, 1100573653, 6)])]

theorem left59_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 359, fromSum⟩ .left 14 5 8 3 59 19 14 14 [(0, 14)] left59_4Hard left59_4Cuts 8 10 = true
  := by decide +kernel

theorem left59_4Table : hardAll true 59 0 left59_4Hard = true := by decide +kernel

theorem left59_4Codes : codes true 59 0 left59_4Cuts = true := by decide +kernel

def left59_5Hard : List Nat := []

def left59_5Cuts : Marks := [([], [(5250653, 1100489444, 31), (5575236, 1100248467, 11), (5635384, 1100205031, 8), (5668359, 1100181376, 6)]),
  ([], [(6125171, 1099864665, 10)])]

theorem left59_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 359, fromSum⟩ .left 14 5 8 3 59 19 14 14 [(0, 14)] left59_5Hard left59_5Cuts 10 12 =
  true := by decide +kernel

theorem left59_5Table : hardAll true 59 0 left59_5Hard = true := by decide +kernel

theorem left59_5Codes : codes true 59 0 left59_5Cuts = true := by decide +kernel

def left59_6Hard : List Nat := []

def left59_6Cuts : Marks := [([], [(6407127, 1099678894, 24), (6569329, 1099575179, 15), (6674651, 1099509024, 8), (6779364, 1099444157, 2)]),
  ([], [(7038723, 1099287260, 18), (7089716, 1099257028, 15)])]

theorem left59_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 359, fromSum⟩ .left 14 5 8 3 59 19 14 14 [(0, 14)] left59_6Hard left59_6Cuts 12 14 =
  true := by decide +kernel

theorem left59_6Table : hardAll true 59 0 left59_6Hard = true := by decide +kernel

theorem left59_6Codes : codes true 59 0 left59_6Cuts = true := by decide +kernel

def left59_7Hard : List Nat := []

def left59_7Cuts : Marks := [([], [(7453241, 1099047103, 25), (7606921, 1098961210, 15), (7775549, 1098830008, 5), (7789687, 1098814691, 4), (7835889, 1098764820, 1), (7850657,
  1098748939, 0)]),
  ([], [(7903169, 1098692701, 29), (7903821, 1098692006, 29), (7999470, 1098590498, 23), (8008938, 1098580514, 23), (8173925, 1098408355, 13), (8208076,
  1098373143, 11), (8302257, 1098276780, 5)])]

theorem left59_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 359, fromSum⟩ .left 14 5 8 3 59 19 14 14 [(0, 14)] left59_7Hard left59_7Cuts 14 16 =
  true := by decide +kernel

theorem left59_7Table : hardAll true 59 0 left59_7Hard = true := by decide +kernel

theorem left59_7Codes : codes true 59 0 left59_7Cuts = true := by decide +kernel

def left60_0Hard : List Nat := [369951]

def left60_0Cuts : Marks := [([], [(45095, 1098099027, 29), (148319, 1097895791, 22), (209560, 1097777502, 19), (341087, 1097529023, 11), (373361, 1097469182, 9)]),
  ([], [(647103, 1096978673, 24), (652881, 1096968636, 24), (758445, 1096787491, 17), (995220, 1096395885, 3)])]

theorem left60_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 358, fromSum⟩ .left 14 5 8 3 60 19 14 14 [(0, 14)] left60_0Hard left60_0Cuts 0 2 = true
  := by decide +kernel

theorem left60_0Table : hardAll true 60 0 left60_0Hard = true := by decide +kernel

theorem left60_0Codes : codes true 60 0 left60_0Cuts = true := by decide +kernel

def left60_1Hard : List Nat := []

def left60_1Cuts : Marks := [([], [(1239771, 1096011451, 20), (1306613, 1095909718, 16), (1361215, 1095827639, 12), (1405278, 1095762064, 10), (1416649, 1095745236, 9), (1431690,
  1095723035, 8), (1435746, 1095717061, 8), (1535773, 1095571238, 2)]),
  ([], [])]

theorem left60_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 358, fromSum⟩ .left 14 5 8 3 60 19 14 14 [(0, 14)] left60_1Hard left60_1Cuts 2 4 = true
  := by decide +kernel

theorem left60_1Table : hardAll true 60 0 left60_1Hard = true := by decide +kernel

theorem left60_1Codes : codes true 60 0 left60_1Cuts = true := by decide +kernel

def left60_2Hard : List Nat := [2608377]

def left60_2Cuts : Marks := [([], [(2211178, 1094657883, 25), (2227631, 1094637067, 24), (2228353, 1094636154, 23), (2349503, 1094484839, 16), (2411499, 1094408703, 12),
  (2602287, 1094179721, 1)]),
  ([], [(2703882, 1094060959, 26), (2940618, 1093792378, 12), (3023845, 1093700565, 7), (3143618, 1093570731, 0)])]

theorem left60_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 358, fromSum⟩ .left 14 5 8 3 60 19 14 14 [(0, 14)] left60_2Hard left60_2Cuts 4 6 = true
  := by decide +kernel

theorem left60_2Table : hardAll true 60 0 left60_2Hard = true := by decide +kernel

theorem left60_2Codes : codes true 60 0 left60_2Cuts = true := by decide +kernel

def left60_3Hard : List Nat := []

def left60_3Cuts : Marks := [([], [(3200751, 1093509729, 28), (3280997, 1093425044, 23), (3371026, 1093331390, 18), (3414472, 1093286698, 15), (3629285, 1093070400, 2), (3651231,
  1093048731, 1)]),
  ([], [(3734270, 1092967434, 28), (3962720, 1092749329, 14), (4190613, 1092539515, 0)])]

theorem left60_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 358, fromSum⟩ .left 14 5 8 3 60 19 14 14 [(0, 14)] left60_3Hard left60_3Cuts 6 8 = true
  := by decide +kernel

theorem left60_3Table : hardAll true 60 0 left60_3Hard = true := by decide +kernel

theorem left60_3Codes : codes true 60 0 left60_3Cuts = true := by decide +kernel

def left60_4Hard : List Nat := []

def left60_4Cuts : Marks := [([], [(4285481, 1092454360, 26), (4359516, 1092388768, 21), (4410356, 1092344158, 18), (4433034, 1092324371, 17), (4575941, 1092201246, 8), (4593860,
  1092185994, 7), (4636691, 1092149707, 4), (4686349, 1092107929, 1)]),
  ([], [(4829828, 1091988944, 25), (4903813, 1091928575, 20), (4924230, 1091912031, 19), (5027954, 1091828744, 13)])]

theorem left60_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 358, fromSum⟩ .left 14 5 8 3 60 19 14 14 [(0, 14)] left60_4Hard left60_4Cuts 8 10 = true
  := by decide +kernel

theorem left60_4Table : hardAll true 60 0 left60_4Hard = true := by decide +kernel

theorem left60_4Codes : codes true 60 0 left60_4Cuts = true := by decide +kernel

def left60_5Hard : List Nat := []

def left60_5Cuts : Marks := [([], []),
  ([], [(5817130, 1091234089, 28), (5856919, 1091205814, 26), (6103892, 1091033701, 11)])]

theorem left60_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 358, fromSum⟩ .left 14 5 8 3 60 19 14 14 [(0, 14)] left60_5Hard left60_5Cuts 10 12 =
  true := by decide +kernel

theorem left60_5Table : hardAll true 60 0 left60_5Hard = true := by decide +kernel

theorem left60_5Codes : codes true 60 0 left60_5Cuts = true := by decide +kernel

def left60_6Hard : List Nat := []

def left60_6Cuts : Marks := [([], [(6360717, 1090860689, 27), (6487947, 1090777138, 20), (6580366, 1090717316, 14)]),
  ([], [(6967637, 1090429484, 22), (6968368, 1090428589, 22), (6987573, 1090405104, 21), (7023718, 1090361061, 19), (7094757, 1090275080, 14), (7167534,
  1090187787, 10)])]

theorem left60_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 358, fromSum⟩ .left 14 5 8 3 60 19 14 14 [(0, 14)] left60_6Hard left60_6Cuts 12 14 =
  true := by decide +kernel

theorem left60_6Table : hardAll true 60 0 left60_6Hard = true := by decide +kernel

theorem left60_6Codes : codes true 60 0 left60_6Cuts = true := by decide +kernel

def left60_7Hard : List Nat := []

def left60_7Cuts : Marks := [([], [(7365726, 1089954037, 30), (7390997, 1089924641, 28), (7409137, 1089903598, 27), (7662622, 1089614363, 12), (7714151, 1089556646, 9), (7783651,
  1089479367, 4), (7785956, 1089476814, 4), (7837751, 1089419654, 1), (7840812, 1089416287, 1)]),
  ([], [(8119712, 1089114582, 16), (8197544, 1089032140, 11), (8348092, 1088874777, 2)])]

theorem left60_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 358, fromSum⟩ .left 14 5 8 3 60 19 14 14 [(0, 14)] left60_7Hard left60_7Cuts 14 16 =
  true := by decide +kernel

theorem left60_7Table : hardAll true 60 0 left60_7Hard = true := by decide +kernel

theorem left60_7Codes : codes true 60 0 left60_7Cuts = true := by decide +kernel

def left61_0Hard : List Nat := []

def left61_0Cuts : Marks := [([], [(432984, 1087982138, 5), (444089, 1087961377, 4), (475006, 1087903837, 3)]),
  ([], [(590144, 1087692909, 27), (714441, 1087470959, 20), (719414, 1087462201, 20), (777340, 1087360847, 16), (872579, 1087196849, 10), (898970,
  1087151974, 9), (923392, 1087110666, 7), (975640, 1087022983, 4), (1029674, 1086933282, 1)])]

theorem left61_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 357, fromSum⟩ .left 14 5 8 3 61 19 14 14 [(0, 14)] left61_0Hard left61_0Cuts 0 2 = true
  := by decide +kernel

theorem left61_0Table : hardAll true 61 0 left61_0Hard = true := by decide +kernel

theorem left61_0Codes : codes true 61 0 left61_0Cuts = true := by decide +kernel

def left61_1Hard : List Nat := []

def left61_1Cuts : Marks := [([], [(1065579, 1086874219, 30), (1125150, 1086777166, 27), (1176836, 1086693895, 24), (1212999, 1086636142, 21), (1280908, 1086528803, 17),
  (1281917, 1086527219, 17), (1323746, 1086461829, 15)]),
  ([], [(1640813, 1085983072, 27), (1776609, 1085786713, 19), (1953127, 1085538780, 8), (2066712, 1085383433, 1), (2088109, 1085354524, 0)])]

theorem left61_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 357, fromSum⟩ .left 14 5 8 3 61 19 14 14 [(0, 14)] left61_1Hard left61_1Cuts 2 4 = true
  := by decide +kernel

theorem left61_1Table : hardAll true 61 0 left61_1Hard = true := by decide +kernel

theorem left61_1Codes : codes true 61 0 left61_1Cuts = true := by decide +kernel

def left61_2Hard : List Nat := []

def left61_2Cuts : Marks := [([], [(2134205, 1085292625, 29), (2141860, 1085282395, 29), (2254150, 1085133927, 22), (2256657, 1085130646, 22), (2353923, 1085004465, 16),
  (2407045, 1084936453, 13), (2476903, 1084847967, 8), (2587161, 1084710461, 2)]),
  ([], [(2635330, 1084651198, 31), (2949752, 1084275952, 11), (3140124, 1084058048, 0)])]

theorem left61_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 357, fromSum⟩ .left 14 5 8 3 61 19 14 14 [(0, 14)] left61_2Hard left61_2Cuts 4 6 = true
  := by decide +kernel

theorem left61_2Table : hardAll true 61 0 left61_2Hard = true := by decide +kernel

theorem left61_2Codes : codes true 61 0 left61_2Cuts = true := by decide +kernel

def left61_3Hard : List Nat := []

def left61_3Cuts : Marks := [([], [(3177635, 1084015900, 30), (3284808, 1083896867, 23), (3361534, 1083812888, 18), (3411728, 1083758496, 15), (3439066, 1083729053, 14),
  (3538015, 1083623525, 8)]),
  ([], [(3986073, 1083165206, 12), (4026282, 1083125565, 10)])]

theorem left61_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 357, fromSum⟩ .left 14 5 8 3 61 19 14 14 [(0, 14)] left61_3Hard left61_3Cuts 6 8 = true
  := by decide +kernel

theorem left61_3Table : hardAll true 61 0 left61_3Hard = true := by decide +kernel

theorem left61_3Codes : codes true 61 0 left61_3Cuts = true := by decide +kernel

def left61_4Hard : List Nat := []

def left61_4Cuts : Marks := [([], [(4199332, 1082957609, 31), (4286777, 1082874333, 26), (4323294, 1082839868, 24), (4648817, 1082540406, 4), (4656675, 1082533344, 3)]),
  ([], [(4775304, 1082427676, 28), (4866550, 1082347562, 22), (4939336, 1082284368, 18), (4939483, 1082284240, 18), (5182908, 1082024237, 3), (5227969,
  1081949094, 0)])]

theorem left61_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 357, fromSum⟩ .left 14 5 8 3 61 19 14 14 [(0, 14)] left61_4Hard left61_4Cuts 8 10 = true
  := by decide +kernel

theorem left61_4Table : hardAll true 61 0 left61_4Hard = true := by decide +kernel

theorem left61_4Codes : codes true 61 0 left61_4Cuts = true := by decide +kernel

def left61_5Hard : List Nat := []

def left61_5Cuts : Marks := [([], [(5309530, 1081814211, 27), (5363736, 1081725359, 24), (5426735, 1081622878, 20), (5473949, 1081546619, 17), (5540207, 1081440377, 13),
  (5545184, 1081432434, 13), (5583163, 1081371980, 11), (5599199, 1081346541, 10), (5622091, 1081310317, 8), (5680822, 1081217862, 5)]),
  ([], [(5784295, 1081056626, 30), (5862463, 1080936199, 26), (6018311, 1080699543, 16), (6049317, 1080652999, 14), (6112877, 1080558132, 10), (6155556,
  1080494841, 8), (6240300, 1080370131, 3), (6289953, 1080297649, 0)])]

theorem left61_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 357, fromSum⟩ .left 14 5 8 3 61 19 14 14 [(0, 14)] left61_5Hard left61_5Cuts 10 12 =
  true := by decide +kernel

theorem left61_5Table : hardAll true 61 0 left61_5Hard = true := by decide +kernel

theorem left61_5Codes : codes true 61 0 left61_5Cuts = true := by decide +kernel

def left61_6Hard : List Nat := []

def left61_6Cuts : Marks := [([], [(6309852, 1080268721, 30), (6315648, 1080260308, 30), (6371756, 1080179164, 27), (6418859, 1080111459, 24), (6426818, 1080100057, 23),
  (6429034, 1080096883, 23), (6439024, 1080082589, 22), (6572955, 1079892565, 14), (6603100, 1079850201, 12), (6607796, 1079843615, 12), (6621375,
  1079824592, 11), (6675844, 1079748581, 8), (6677266, 1079746602, 8), (6713491, 1079696322, 6), (6752661, 1079642190, 3), (6783093, 1079600299, 1),
  (6796971, 1079581245, 1), (6801088, 1079575598, 0)]),
  ([], [(6819687, 1079550119, 31), (6856982, 1079499193, 29), (6863087, 1079490876, 29), (6993608, 1079314449, 21), (7035512, 1079258351, 18), (7058738,
  1079227372, 17), (7115514, 1079151977, 13), (7237928, 1078991017, 6)])]

theorem left61_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 357, fromSum⟩ .left 14 5 8 3 61 19 14 14 [(0, 14)] left61_6Hard left61_6Cuts 12 14 =
  true := by decide +kernel

theorem left61_6Table : hardAll true 61 0 left61_6Hard = true := by decide +kernel

theorem left61_6Codes : codes true 61 0 left61_6Cuts = true := by decide +kernel

def left61_7Hard : List Nat := []

def left61_7Cuts : Marks := [([], [(7390148, 1078793848, 28), (7450809, 1078716176, 25), (7451696, 1078715044, 25)]),
  ([], [(7917799, 1078134657, 28), (8073812, 1077946585, 19), (8088949, 1077928495, 18), (8159708, 1077844303, 13), (8178725, 1077821778, 12), (8228705,
  1077762784, 9), (8246668, 1077741652, 8), (8247113, 1077741129, 8), (8310917, 1077666382, 4), (8330379, 1077643675, 3)])]

theorem left61_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 357, fromSum⟩ .left 14 5 8 3 61 19 14 14 [(0, 14)] left61_7Hard left61_7Cuts 14 16 =
  true := by decide +kernel

theorem left61_7Table : hardAll true 61 0 left61_7Hard = true := by decide +kernel

theorem left61_7Codes : codes true 61 0 left61_7Cuts = true := by decide +kernel

def left62_0Hard : List Nat := []

def left62_0Cuts : Marks := [([], [(15274, 1077540653, 31), (179689, 1077166746, 21), (207482, 1077104700, 19), (244509, 1077022549, 17), (405981, 1076670875, 7), (415629,
  1076650193, 6), (448685, 1076579607, 4)]),
  ([], [(608337, 1076244564, 26), (649925, 1076158839, 24), (735510, 1075984372, 19), (898346, 1075659425, 9)])]

theorem left62_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 356, fromSum⟩ .left 14 5 8 3 62 19 14 14 [(0, 14)] left62_0Hard left62_0Cuts 0 2 = true
  := by decide +kernel

theorem left62_0Table : hardAll true 62 0 left62_0Hard = true := by decide +kernel

theorem left62_0Codes : codes true 62 0 left62_0Cuts = true := by decide +kernel

def left62_1Hard : List Nat := []

def left62_1Cuts : Marks := [([], [(1098542, 1075271853, 28), (1143920, 1075185745, 26), (1221852, 1075039314, 21), (1302155, 1074890297, 16), (1327889, 1074842935, 14),
  (1377005, 1074753063, 11), (1499055, 1074532626, 4)]),
  ([], [(1657512, 1074252360, 26), (1808497, 1073991242, 17), (2002943, 1073584224, 5), (2032085, 1073487341, 3)])]

theorem left62_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 356, fromSum⟩ .left 14 5 8 3 62 19 14 14 [(0, 14)] left62_1Hard left62_1Cuts 2 4 = true
  := by decide +kernel

theorem left62_1Table : hardAll true 62 0 left62_1Hard = true := by decide +kernel

theorem left62_1Codes : codes true 62 0 left62_1Cuts = true := by decide +kernel

def left62_2Hard : List Nat := []

def left62_2Cuts : Marks := [([], [(2163945, 1073053671, 27), (2201714, 1072930840, 25), (2220157, 1072871080, 24), (2333290, 1072507597, 17), (2382966, 1072349641, 14),
  (2510900, 1071947334, 6)]),
  ([], [(2698136, 1071369734, 27), (2754339, 1071198846, 23), (2878981, 1070823802, 16), (2930726, 1070669658, 13), (2950620, 1070610634, 11), (2969704,
  1070554135, 10), (3074296, 1070246586, 4), (3129340, 1070086131, 1), (3129575, 1070085448, 0)])]

theorem left62_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 356, fromSum⟩ .left 14 5 8 3 62 19 14 14 [(0, 14)] left62_2Hard left62_2Cuts 4 6 = true
  := by decide +kernel

theorem left62_2Table : hardAll true 62 0 left62_2Hard = true := by decide +kernel

theorem left62_2Codes : codes true 62 0 left62_2Cuts = true := by decide +kernel

def left62_3Hard : List Nat := []

def left62_3Cuts : Marks := [([], [(3168225, 1069973349, 30), (3493833, 1069046610, 10), (3542015, 1068912035, 7), (3588911, 1068781655, 4), (3599893, 1068751208, 4)]),
  ([], [(3787237, 1068236645, 24), (3844384, 1068081453, 21), (3922563, 1067870433, 16)])]

theorem left62_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 356, fromSum⟩ .left 14 5 8 3 62 19 14 14 [(0, 14)] left62_3Hard left62_3Cuts 6 8 = true
  := by decide +kernel

theorem left62_3Table : hardAll true 62 0 left62_3Hard = true := by decide +kernel

theorem left62_3Codes : codes true 62 0 left62_3Cuts = true := by decide +kernel

def left62_4Hard : List Nat := []

def left62_4Cuts : Marks := [([], [(4210091, 1067106563, 31), (4245070, 1067014886, 28), (4361067, 1066712712, 21), (4428497, 1066538325, 17), (4489199, 1066382113, 14)]),
  ([], [(4775033, 1065655929, 28), (4817697, 1065548805, 25), (4900963, 1065328046, 20), (4903143, 1065317177, 20), (5051124, 1064583015, 11), (5067148,
  1064503938, 10), (5146669, 1064112688, 5), (5218683, 1063760030, 1)])]

theorem left62_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 356, fromSum⟩ .left 14 5 8 3 62 19 14 14 [(0, 14)] left62_4Hard left62_4Cuts 8 10 = true
  := by decide +kernel

theorem left62_4Table : hardAll true 62 0 left62_4Hard = true := by decide +kernel

theorem left62_4Codes : codes true 62 0 left62_4Cuts = true := by decide +kernel

def left62_5Hard : List Nat := []

def left62_5Cuts : Marks := [([(32, .cols .cell .cell)], [(5243930, 1063636756, 31), (5253133, 1063591868, 31), (5256443, 1063575728, 31), (5275462, 1063483057, 30), (5281477,
  1063453770, 29), (5286740, 1063428152, 29), (5418752, 1062788150, 21), (5457433, 1062601528, 18), (5464563, 1062567171, 18), (5480403, 1062490895,
  17), (5488549, 1062451693, 17), (5496132, 1062415218, 16), (5512862, 1062334795, 15), (5541479, 1062197400, 13), (5583413, 1061996447, 11),
  (5652516, 1061666260, 6), (5760096, 1061154533, 0), (5761037, 1061150068, 0)]),
  ([], [(5889209, 1060543921, 24), (5921970, 1060389574, 22), (6067319, 1059707526, 13), (6137186, 1059381199, 9), (6192209, 1059124870, 6), (6228655,
  1058955395, 3), (6238526, 1058909538, 3)])]

theorem left62_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 356, fromSum⟩ .left 14 5 8 3 62 19 14 14 [(0, 13), (0, 14)] left62_5Hard left62_5Cuts 10
  12 = true := by decide +kernel

theorem left62_5Table : hardAll true 62 0 left62_5Hard = true := by decide +kernel

theorem left62_5Codes : codes true 62 0 left62_5Cuts = true := by decide +kernel

def left62_6Hard : List Nat := []

def left62_6Cuts : Marks := [([(10, .cols .cell .cell)], [(6292485, 1058659170, 31), (6329843, 1058486134, 29), (6426330, 1058040331, 23), (6499985, 1057701050, 19), (6510987,
  1057650446, 18), (6586653, 1057302914, 13), (6611692, 1057188100, 12), (6684119, 1056748398, 8), (6713632, 1056478578, 6), (6753245, 1056116793, 3),
  (6765506, 1056004898, 3), (6768779, 1055975035, 2), (6785144, 1055825761, 1), (6808939, 1055608839, 0), (6813680, 1055565636, 0)]),
  ([], [(6829660, 1055420059, 31), (6830355, 1055413729, 31), (6873877, 1055017572, 28), (6966204, 1054178675, 22), (6987757, 1053983123, 21), (7049157,
  1053426593, 17), (7088657, 1053068987, 15), (7144356, 1052565263, 11), (7154805, 1052470833, 11), (7189090, 1052161136, 9), (7194034, 1052116496,
  8), (7254929, 1051567016, 5), (7258661, 1051533363, 4), (7294235, 1051212686, 2), (7315363, 1051022332, 1)])]

theorem left62_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 356, fromSum⟩ .left 14 5 8 3 62 19 14 14 [(0, 13), (0, 14)] left62_6Hard left62_6Cuts 12
  14 = true := by decide +kernel

theorem left62_6Table : hardAll true 62 0 left62_6Hard = true := by decide +kernel

theorem left62_6Codes : codes true 62 0 left62_6Cuts = true := by decide +kernel

end AsIf.Digamma
