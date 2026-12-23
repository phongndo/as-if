import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades left50, left51, left52, left53, left54, left55. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def left50_7Hard : List Nat := [8358108]

def left50_7Cuts : Marks := [([], [(7489904, 1174879314, 22), (7650008, 1174790835, 13), (7682972, 1174772838, 11), (7768259, 1174726612, 5)]),
  ([], [(7874662, 1174669623, 31), (7925026, 1174642907, 28), (8081418, 1174560988, 18), (8096989, 1174552917, 17), (8387702, 1174404843, 0)])]

theorem left50_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 368, nearZero⟩ .left 14 5 8 3 50 19 14 14 [(0, 14)] left50_7Hard left50_7Cuts 14 16 =
  true := by decide +kernel

theorem left50_7Table : hardAll true 50 0 left50_7Hard = true := by decide +kernel

theorem left50_7Codes : codes true 50 0 left50_7Cuts = true := by decide +kernel

def left51_0Hard : List Nat := []

def left51_0Cuts : Marks := [([(21, .cols .cell (.cols .cell .cell)), (31, .cell)], [(11959, 1174380053, 31), (33282, 1174337636, 29), (58817, 1174287123, 28), (96502,
  1174213129, 26), (101082, 1174204180, 25), (113833, 1174179319, 25), (174687, 1174061690, 21), (199602, 1174014011, 19), (347107, 1173737308, 10),
  (472726, 1173508923, 3), (478562, 1173498470, 2)]),
  ([], [(593473, 1173295416, 27), (611161, 1173264621, 26), (759056, 1173011795, 17), (767156, 1172998185, 17), (789259, 1172961165, 15), (796216,
  1172949551, 15), (1047802, 1172541025, 0)])]

theorem left51_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 367, nearZero⟩ .left 14 5 8 3 51 19 14 14 [(0, 12), (0, 13), (0, 14)] left51_0Hard
  left51_0Cuts 0 2 = true := by decide +kernel

theorem left51_0Table : hardAll true 51 0 left51_0Hard = true := by decide +kernel

theorem left51_0Codes : codes true 51 0 left51_0Cuts = true := by decide +kernel

def left51_1Hard : List Nat := []

def left51_1Cuts : Marks := [([], [(1079791, 1172490638, 30), (1241629, 1172240846, 20), (1260785, 1172211835, 19), (1300377, 1172152235, 16), (1355455, 1172070130, 13),
  (1560868, 1171771938, 0), (1562263, 1171769955, 0)]),
  ([], [(1609044, 1171703775, 29), (1623606, 1171683302, 28), (1641810, 1171657791, 27), (1645621, 1171652462, 27), (1892716, 1171315375, 12), (1959080,
  1171227585, 8), (1979924, 1171200243, 7)])]

theorem left51_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 367, nearZero⟩ .left 14 5 8 3 51 19 14 14 [(0, 14)] left51_1Hard left51_1Cuts 2 4 = true
  := by decide +kernel

theorem left51_1Table : hardAll true 51 0 left51_1Hard = true := by decide +kernel

theorem left51_1Codes : codes true 51 0 left51_1Cuts = true := by decide +kernel

def left51_2Hard : List Nat := []

def left51_2Cuts : Marks := [([], [(2109474, 1171032741, 31), (2193730, 1170926003, 26), (2239665, 1170868523, 23), (2247367, 1170858934, 22), (2256076, 1170848109, 22),
  (2367102, 1170711631, 15), (2492996, 1170560246, 7), (2586304, 1170450285, 2)]),
  ([], [(2748093, 1170263990, 24), (3136905, 1169837673, 0)])]

theorem left51_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 367, nearZero⟩ .left 14 5 8 3 51 19 14 14 [(0, 14)] left51_2Hard left51_2Cuts 4 6 = true
  := by decide +kernel

theorem left51_2Table : hardAll true 51 0 left51_2Hard = true := by decide +kernel

theorem left51_2Codes : codes true 51 0 left51_2Cuts = true := by decide +kernel

def left51_3Hard : List Nat := []

def left51_3Cuts : Marks := [([], [(3165286, 1169807678, 30), (3187865, 1169783920, 29), (3282185, 1169685670, 23), (3568602, 1169396815, 6)]),
  ([], [(3959956, 1169023794, 14), (4066428, 1168926366, 7), (4089365, 1168905596, 6), (4181442, 1168822976, 0)])]

theorem left51_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 367, nearZero⟩ .left 14 5 8 3 51 19 14 14 [(0, 14)] left51_3Hard left51_3Cuts 6 8 = true
  := by decide +kernel

theorem left51_3Table : hardAll true 51 0 left51_3Hard = true := by decide +kernel

theorem left51_3Codes : codes true 51 0 left51_3Cuts = true := by decide +kernel

def left51_4Hard : List Nat := []

def left51_4Cuts : Marks := [([], [(4281360, 1168734680, 26), (4296170, 1168721712, 25), (4324393, 1168697080, 24), (4429665, 1168606164, 17), (4628635, 1168438342, 5), (4712984,
  1168368735, 0)]),
  ([(10, .cols .cell .cell)], [(4749545, 1168338842, 30), (4982690, 1168152063, 15), (4998846, 1168139361, 14), (5006829, 1168133097, 14), (5225813,
  1167964105, 1)])]

theorem left51_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 367, nearZero⟩ .left 14 5 8 3 51 19 14 14 [(0, 13), (0, 14)] left51_4Hard left51_4Cuts 8
  10 = true := by decide +kernel

theorem left51_4Table : hardAll true 51 0 left51_4Hard = true := by decide +kernel

theorem left51_4Codes : codes true 51 0 left51_4Cuts = true := by decide +kernel

def left51_5Hard : List Nat := []

def left51_5Cuts : Marks := [([], [(5334987, 1167881869, 26), (5366756, 1167858184, 24), (5469066, 1167782645, 18), (5482548, 1167772775, 17), (5591135, 1167693966, 10),
  (5671238, 1167636609, 5), (5758732, 1167574704, 0)]),
  ([], [(5772989, 1167564688, 31), (5931658, 1167454576, 21), (6043328, 1167378530, 15), (6141115, 1167312900, 9), (6176690, 1167289241, 7)])]

theorem left51_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 367, nearZero⟩ .left 14 5 8 3 51 19 14 14 [(0, 14)] left51_5Hard left51_5Cuts 10 12 =
  true := by decide +kernel

theorem left51_5Table : hardAll true 51 0 left51_5Hard = true := by decide +kernel

theorem left51_5Codes : codes true 51 0 left51_5Cuts = true := by decide +kernel

def left51_6Hard : List Nat := []

def left51_6Cuts : Marks := [([], [(6409186, 1167137429, 24), (6498965, 1167080074, 19), (6513646, 1167070761, 18), (6524673, 1167063778, 17), (6671810, 1166971580, 8), (6715698,
  1166944427, 6), (6738677, 1166930273, 4), (6768437, 1166912007, 2)]),
  ([], [(6827747, 1166875815, 31), (6967637, 1166791558, 22), (7024565, 1166757708, 19), (7115889, 1166703925, 13), (7292756, 1166601546, 2), (7326435,
  1166582311, 0)])]

theorem left51_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 367, nearZero⟩ .left 14 5 8 3 51 19 14 14 [(0, 14)] left51_6Hard left51_6Cuts 12 14 =
  true := by decide +kernel

theorem left51_6Table : hardAll true 51 0 left51_6Hard = true := by decide +kernel

theorem left51_6Codes : codes true 51 0 left51_6Cuts = true := by decide +kernel

def left51_7Hard : List Nat := []

def left51_7Cuts : Marks := [([], [(7488588, 1166490849, 22), (7774162, 1166334232, 5), (7846982, 1166295176, 1)]),
  ([], [(8057999, 1166183957, 20)])]

theorem left51_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 367, nearZero⟩ .left 14 5 8 3 51 19 14 14 [(0, 14)] left51_7Hard left51_7Cuts 14 16 =
  true := by decide +kernel

theorem left51_7Table : hardAll true 51 0 left51_7Hard = true := by decide +kernel

theorem left51_7Codes : codes true 51 0 left51_7Cuts = true := by decide +kernel

def left52_0Hard : List Nat := [297297]

def left52_0Cuts : Marks := [([(31, .cell)], [(123791, 1165770165, 24), (267897, 1165494934, 15), (410883, 1165230751, 6)]),
  ([], [(563944, 1164957307, 29), (581394, 1164926725, 28), (759576, 1164621129, 17), (775609, 1164594215, 16), (879029, 1164422838, 10)])]

theorem left52_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 366, nearZero⟩ .left 14 5 8 3 52 19 14 14 [(0, 14)] left52_0Hard left52_0Cuts 0 2 = true
  := by decide +kernel

theorem left52_0Table : hardAll true 52 0 left52_0Hard = true := by decide +kernel

theorem left52_0Codes : codes true 52 0 left52_0Cuts = true := by decide +kernel

def left52_1Hard : List Nat := []

def left52_1Cuts : Marks := [([], [(1049954, 1164147834, 31), (1089905, 1164084986, 29), (1169550, 1163961262, 24), (1190090, 1163929688, 23), (1216504, 1163889282, 21),
  (1268554, 1163810310, 18), (1432727, 1163566701, 8), (1469709, 1163512946, 6)]),
  ([], [(1668135, 1163231271, 26), (1708658, 1163175107, 23), (1784947, 1163070588, 19), (1984677, 1162804231, 6)])]

theorem left52_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 366, nearZero⟩ .left 14 5 8 3 52 19 14 14 [(0, 14)] left52_1Hard left52_1Cuts 2 4 = true
  := by decide +kernel

theorem left52_1Table : hardAll true 52 0 left52_1Hard = true := by decide +kernel

theorem left52_1Codes : codes true 52 0 left52_1Cuts = true := by decide +kernel

def left52_2Hard : List Nat := []

def left52_2Cuts : Marks := [([], [(2162294, 1162575835, 28), (2430975, 1162244593, 11), (2443783, 1162229213, 10), (2460253, 1162209488, 9), (2482047, 1162183480, 8), (2508721,
  1162151791, 6), (2547508, 1162105985, 4), (2603434, 1162040509, 1)]),
  ([], [(2686100, 1161944939, 28), (2763564, 1161856668, 23), (2887632, 1161717818, 15), (2919887, 1161682218, 13), (2952986, 1161645898, 11), (3051976,
  1161538530, 5)])]

theorem left52_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 366, nearZero⟩ .left 14 5 8 3 52 19 14 14 [(0, 14)] left52_2Hard left52_2Cuts 4 6 = true
  := by decide +kernel

theorem left52_2Table : hardAll true 52 0 left52_2Hard = true := by decide +kernel

theorem left52_2Codes : codes true 52 0 left52_2Cuts = true := by decide +kernel

def left52_3Hard : List Nat := []

def left52_3Cuts : Marks := [([], [(3180530, 1161401836, 29), (3235634, 1161344169, 26), (3247641, 1161331676, 25), (3253375, 1161325719, 25), (3420920, 1161154213, 15),
  (3479163, 1161095727, 11), (3539168, 1161036069, 7), (3629585, 1160947299, 2), (3644249, 1160933028, 1)]),
  ([], [(3710895, 1160868605, 29), (3775995, 1160806357, 25), (3905272, 1160684697, 17), (3948644, 1160644452, 14), (4067494, 1160535607, 7), (4126912,
  1160481966, 4)])]

theorem left52_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 366, nearZero⟩ .left 14 5 8 3 52 19 14 14 [(0, 14)] left52_3Hard left52_3Cuts 6 8 = true
  := by decide +kernel

theorem left52_3Table : hardAll true 52 0 left52_3Hard = true := by decide +kernel

theorem left52_3Codes : codes true 52 0 left52_3Cuts = true := by decide +kernel

def left52_4Hard : List Nat := []

def left52_4Cuts : Marks := [([], [(4201423, 1160415415, 31), (4230186, 1160389935, 29), (4311245, 1160318750, 24), (4320461, 1160310713, 24), (4343259, 1160290885, 22),
  (4496220, 1160159658, 13)]),
  ([], [(4758971, 1159941370, 29), (4834693, 1159880072, 24), (4861186, 1159858791, 23), (5055865, 1159704984, 11), (5160522, 1159624126, 5)])]

theorem left52_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 366, nearZero⟩ .left 14 5 8 3 52 19 14 14 [(0, 14)] left52_4Hard left52_4Cuts 8 10 =
  true := by decide +kernel

theorem left52_4Table : hardAll true 52 0 left52_4Hard = true := by decide +kernel

theorem left52_4Codes : codes true 52 0 left52_4Cuts = true := by decide +kernel

def left52_5Hard : List Nat := []

def left52_5Cuts : Marks := [([], [(5290853, 1159525162, 29), (5530726, 1159347864, 14), (5588780, 1159305869, 10)]),
  ([], [(5823957, 1159139257, 28), (5828402, 1159136162, 28), (5937942, 1159060473, 21), (6050494, 1158983899, 14), (6074427, 1158967770, 13), (6150164,
  1158917078, 8), (6268407, 1158838985, 1), (6281300, 1158830547, 0)])]

theorem left52_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 366, nearZero⟩ .left 14 5 8 3 52 19 14 14 [(0, 14)] left52_5Hard left52_5Cuts 10 12 =
  true := by decide +kernel

theorem left52_5Table : hardAll true 52 0 left52_5Hard = true := by decide +kernel

theorem left52_5Codes : codes true 52 0 left52_5Cuts = true := by decide +kernel

def left52_6Hard : List Nat := []

def left52_6Cuts : Marks := [([], [(6299786, 1158818472, 31), (6327681, 1158800310, 29), (6782635, 1158513524, 2), (6792151, 1158507710, 1)]),
  ([], [(7102911, 1158321738, 14), (7291817, 1158212290, 2)])]

theorem left52_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 366, nearZero⟩ .left 14 5 8 3 52 19 14 14 [(0, 14)] left52_6Hard left52_6Cuts 12 14 =
  true := by decide +kernel

theorem left52_6Table : hardAll true 52 0 left52_6Hard = true := by decide +kernel

theorem left52_6Codes : codes true 52 0 left52_6Cuts = true := by decide +kernel

def left52_7Hard : List Nat := [7527812]

def left52_7Cuts : Marks := [([], [(7497462, 1158096105, 22), (7541715, 1158071495, 19), (7806952, 1157926810, 3), (7818213, 1157920771, 2)]),
  ([], [(8117284, 1157763429, 16), (8339001, 1157650413, 3), (8339850, 1157649986, 2), (8373220, 1157633238, 0)])]

theorem left52_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 366, nearZero⟩ .left 14 5 8 3 52 19 14 14 [(0, 14)] left52_7Hard left52_7Cuts 14 16 =
  true := by decide +kernel

theorem left52_7Table : hardAll true 52 0 left52_7Hard = true := by decide +kernel

theorem left52_7Codes : codes true 52 0 left52_7Cuts = true := by decide +kernel

def left53_0Hard : List Nat := []

def left53_0Cuts : Marks := [([], [(42708, 1157538185, 29), (195510, 1157241054, 20), (251014, 1157135727, 16), (384371, 1156888108, 8), (481576, 1156712308, 2)]),
  ([], [(533196, 1156620508, 31), (637947, 1156437447, 25), (671935, 1156378961, 22), (729923, 1156280180, 19), (816078, 1156135718, 14), (866329,
  1156052700, 11), (1003066, 1155831298, 2)])]

theorem left53_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 365, nearZero⟩ .left 14 5 8 3 53 19 14 14 [(0, 14)] left53_0Hard left53_0Cuts 0 2 = true
  := by decide +kernel

theorem left53_0Table : hardAll true 53 0 left53_0Hard = true := by decide +kernel

theorem left53_0Codes : codes true 53 0 left53_0Cuts = true := by decide +kernel

def left53_1Hard : List Nat := []

def left53_1Cuts : Marks := [([(2, .cols .cell (.cols .cell .cell))], [(1193923, 1155532833, 23), (1332080, 1155324092, 14), (1401598, 1155221287, 10), (1550747, 1155005572, 1),
  (1551032, 1155005165, 1), (1554964, 1154999567, 1), (1564651, 1154985791, 0)]),
  ([], [(1701758, 1154793661, 24), (1855690, 1154584080, 14), (1869746, 1154565256, 13), (1898844, 1154526452, 12)])]

theorem left53_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 365, nearZero⟩ .left 14 5 8 3 53 19 14 14 [(0, 12), (0, 13), (0, 14)] left53_1Hard
  left53_1Cuts 2 4 = true := by decide +kernel

theorem left53_1Table : hardAll true 53 0 left53_1Hard = true := by decide +kernel

theorem left53_1Codes : codes true 53 0 left53_1Cuts = true := by decide +kernel

def left53_2Hard : List Nat := []

def left53_2Cuts : Marks := [([], [(2161736, 1154185562, 28), (2424360, 1153861571, 12), (2461543, 1153816968, 9)]),
  ([], [(2745533, 1153486125, 24), (2807170, 1153416536, 20), (2915835, 1153295700, 14), (3017191, 1153185068, 7), (3031911, 1153169163, 6), (3111476,
  1153083904, 2), (3118355, 1153076587, 1)])]

theorem left53_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 365, nearZero⟩ .left 14 5 8 3 53 19 14 14 [(0, 14)] left53_2Hard left53_2Cuts 4 6 = true
  := by decide +kernel

theorem left53_2Table : hardAll true 53 0 left53_2Hard = true := by decide +kernel

theorem left53_2Codes : codes true 53 0 left53_2Cuts = true := by decide +kernel

def left53_3Hard : List Nat := []

def left53_3Cuts : Marks := [([], [(3326120, 1152859673, 20), (3344967, 1152840376, 19), (3347282, 1152838009, 19), (3381043, 1152803611, 17), (3429731, 1152754349, 14),
  (3608061, 1152577330, 3)]),
  ([], [(3760301, 1152430322, 26)])]

theorem left53_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 365, nearZero⟩ .left 14 5 8 3 53 19 14 14 [(0, 14)] left53_3Hard left53_3Cuts 6 8 = true
  := by decide +kernel

theorem left53_3Table : hardAll true 53 0 left53_3Hard = true := by decide +kernel

theorem left53_3Codes : codes true 53 0 left53_3Cuts = true := by decide +kernel

def left53_4Hard : List Nat := [4445799]

def left53_4Cuts : Marks := [([], [(4260145, 1151972539, 27), (4354858, 1151889844, 22), (4380643, 1151867542, 20), (4469881, 1151791052, 15), (4535323, 1151735630, 11),
  (4614567, 1151669267, 6), (4642386, 1151646161, 4)]),
  ([], [(4928759, 1151413916, 19), (4944680, 1151401296, 18), (5162733, 1151231452, 4), (5189869, 1151210696, 3)])]

theorem left53_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 365, nearZero⟩ .left 14 5 8 3 53 19 14 14 [(0, 14)] left53_4Hard left53_4Cuts 8 10 =
  true := by decide +kernel

theorem left53_4Table : hardAll true 53 0 left53_4Hard = true := by decide +kernel

theorem left53_4Codes : codes true 53 0 left53_4Cuts = true := by decide +kernel

def left53_5Hard : List Nat := []

def left53_5Cuts : Marks := [([], [(5540552, 1150949751, 13), (5692646, 1150840619, 4), (5738442, 1150808218, 1)]),
  ([], [(6034547, 1150603695, 15), (6159052, 1150520183, 8)])]

theorem left53_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 365, nearZero⟩ .left 14 5 8 3 53 19 14 14 [(0, 14)] left53_5Hard left53_5Cuts 10 12 =
  true := by decide +kernel

theorem left53_5Table : hardAll true 53 0 left53_5Hard = true := by decide +kernel

theorem left53_5Codes : codes true 53 0 left53_5Cuts = true := by decide +kernel

def left53_6Hard : List Nat := []

def left53_6Cuts : Marks := [([], [(6625859, 1150219407, 11), (6644752, 1150207627, 10), (6647627, 1150205837, 10)]),
  ([], [(6904967, 1150048341, 26), (6912233, 1150043970, 26), (6958886, 1150016011, 23), (7004176, 1149989029, 20), (7270768, 1149833374, 4)])]

theorem left53_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 365, nearZero⟩ .left 14 5 8 3 53 19 14 14 [(0, 14)] left53_6Hard left53_6Cuts 12 14 =
  true := by decide +kernel

theorem left53_6Table : hardAll true 53 0 left53_6Hard = true := by decide +kernel

theorem left53_6Codes : codes true 53 0 left53_6Cuts = true := by decide +kernel

def left53_7Hard : List Nat := [8012910]

def left53_7Cuts : Marks := [([], [(7453956, 1149729451, 25), (7465910, 1149722754, 24), (7539617, 1149681676, 19), (7655969, 1149617602, 12), (7669309, 1149610315, 11),
  (7812096, 1149533068, 3), (7862461, 1149506145, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) .cell)], [(7957578, 1149455753, 26), (8044233, 1149410350, 21), (8289639, 1149284333, 6)])]

theorem left53_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 365, nearZero⟩ .left 14 5 8 3 53 19 14 14 [(0, 11), (0, 12), (0, 13), (0, 14)]
  left53_7Hard left53_7Cuts 14 16 = true := by decide +kernel

theorem left53_7Table : hardAll true 53 0 left53_7Hard = true := by decide +kernel

theorem left53_7Codes : codes true 53 0 left53_7Cuts = true := by decide +kernel

def left54_0Hard : List Nat := []

def left54_0Cuts : Marks := [([(4, .cols .cell .cell)], [(100896, 1149030418, 25), (287608, 1148673663, 14), (287792, 1148673320, 14), (324455, 1148605066, 12), (384168,
  1148495121, 8), (446641, 1148381686, 4), (486187, 1148310707, 2)]),
  ([], [(574308, 1148154793, 28), (576501, 1148150953, 28), (652621, 1148018784, 24), (756529, 1147841919, 17), (779910, 1147802675, 16), (849874,
  1147686427, 12), (937010, 1147544086, 6)])]

theorem left54_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 364, nearZero⟩ .left 14 5 8 3 54 19 14 14 [(0, 13), (0, 14)] left54_0Hard left54_0Cuts 0
  2 = true := by decide +kernel

theorem left54_0Table : hardAll true 54 0 left54_0Hard = true := by decide +kernel

theorem left54_0Codes : codes true 54 0 left54_0Cuts = true := by decide +kernel

def left54_1Hard : List Nat := []

def left54_1Cuts : Marks := [([(21, .cols .cell .cell)], [(1229340, 1147085390, 20), (1241303, 1147067213, 20), (1243002, 1147064635, 20), (1438544, 1146773882, 8)]),
  ([], [(1598082, 1146545097, 30), (1638627, 1146488115, 27), (1667973, 1146447158, 26), (1693024, 1146412384, 24), (1806729, 1146256694, 17), (1837114,
  1146215677, 15), (1920429, 1146104446, 10)])]

theorem left54_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 364, nearZero⟩ .left 14 5 8 3 54 19 14 14 [(0, 13), (0, 14)] left54_1Hard left54_1Cuts 2
  4 = true := by decide +kernel

theorem left54_1Table : hardAll true 54 0 left54_1Hard = true := by decide +kernel

theorem left54_1Codes : codes true 54 0 left54_1Cuts = true := by decide +kernel

def left54_2Hard : List Nat := []

def left54_2Cuts : Marks := [([], [(2161708, 1145792236, 28), (2396895, 1145501354, 13), (2572183, 1145292674, 3)]),
  ([], [(2839272, 1144987232, 18), (2929515, 1144887289, 13), (2965098, 1144848319, 11), (3055613, 1144750277, 5), (3110641, 1144691429, 2)])]

theorem left54_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 364, nearZero⟩ .left 14 5 8 3 54 19 14 14 [(0, 14)] left54_2Hard left54_2Cuts 4 6 = true
  := by decide +kernel

theorem left54_2Table : hardAll true 54 0 left54_2Hard = true := by decide +kernel

theorem left54_2Codes : codes true 54 0 left54_2Cuts = true := by decide +kernel

def left54_3Hard : List Nat := []

def left54_3Cuts : Marks := [([], [(3222254, 1144573779, 27), (3348840, 1144443054, 19)]),
  ([], [(3803086, 1143996304, 23), (3833914, 1143967187, 21), (3860885, 1143941835, 20), (3917460, 1143889014, 16), (3969971, 1143840421, 13), (4039167,
  1143777015, 9), (4109433, 1143713347, 5)])]

theorem left54_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 364, nearZero⟩ .left 14 5 8 3 54 19 14 14 [(0, 14)] left54_3Hard left54_3Cuts 6 8 = true
  := by decide +kernel

theorem left54_3Table : hardAll true 54 0 left54_3Hard = true := by decide +kernel

theorem left54_3Codes : codes true 54 0 left54_3Cuts = true := by decide +kernel

def left54_4Hard : List Nat := []

def left54_4Cuts : Marks := [([], [(4411339, 1143447745, 18), (4417040, 1143442849, 18)]),
  ([], [(4743454, 1143169671, 30), (4804293, 1143120249, 26), (4840968, 1143090676, 24), (4909112, 1143036161, 20), (4956691, 1142998429, 17), (4961699,
  1142994472, 17), (5091119, 1142893259, 9)])]

theorem left54_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 364, nearZero⟩ .left 14 5 8 3 54 19 14 14 [(0, 14)] left54_4Hard left54_4Cuts 8 10 =
  true := by decide +kernel

theorem left54_4Table : hardAll true 54 0 left54_4Hard = true := by decide +kernel

theorem left54_4Codes : codes true 54 0 left54_4Cuts = true := by decide +kernel

def left54_5Hard : List Nat := []

def left54_5Cuts : Marks := [([], [(5355391, 1142692502, 25), (5396118, 1142662249, 22), (5591200, 1142519777, 10)]),
  ([(20, .cols .cell .cell)], [(5964364, 1142258038, 19), (5970806, 1142253638, 19), (5979574, 1142247658, 19), (6013810, 1142224374, 16), (6029481,
  1142213753, 15), (6172698, 1142117747, 7), (6234147, 1142077130, 3)])]

theorem left54_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 364, nearZero⟩ .left 14 5 8 3 54 19 14 14 [(0, 13), (0, 14)] left54_5Hard left54_5Cuts
  10 12 = true := by decide +kernel

theorem left54_5Table : hardAll true 54 0 left54_5Hard = true := by decide +kernel

theorem left54_5Codes : codes true 54 0 left54_5Cuts = true := by decide +kernel

def left54_6Hard : List Nat := []

def left54_6Cuts : Marks := [([], [(6433169, 1141947894, 23), (6433425, 1141947730, 23), (6604686, 1141839271, 12), (6644410, 1141814467, 10), (6657407, 1141806381, 9)]),
  ([], [(7026139, 1141582629, 19), (7114253, 1141530736, 13), (7296455, 1141425282, 2)])]

theorem left54_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 364, nearZero⟩ .left 14 5 8 3 54 19 14 14 [(0, 14)] left54_6Hard left54_6Cuts 12 14 =
  true := by decide +kernel

theorem left54_6Table : hardAll true 54 0 left54_6Hard = true := by decide +kernel

theorem left54_6Codes : codes true 54 0 left54_6Cuts = true := by decide +kernel

def left54_7Hard : List Nat := []

def left54_7Cuts : Marks := [([], [(7363919, 1141386854, 30), (7731252, 1141183262, 8)]),
  ([], [(8008419, 1141035681, 23), (8037836, 1141020310, 21), (8144571, 1140964999, 14), (8229590, 1140921448, 9), (8250774, 1140910667, 8)])]

theorem left54_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 364, nearZero⟩ .left 14 5 8 3 54 19 14 14 [(0, 14)] left54_7Hard left54_7Cuts 14 16 =
  true := by decide +kernel

theorem left54_7Table : hardAll true 54 0 left54_7Hard = true := by decide +kernel

theorem left54_7Codes : codes true 54 0 left54_7Cuts = true := by decide +kernel

def left55_0Hard : List Nat := []

def left55_0Cuts : Marks := [([(22, .cols .cell .cell)], [(69281, 1140694240, 27), (91190, 1140651249, 26), (166063, 1140505987, 21), (170252, 1140497936, 21), (174244,
  1140490269, 21), (214892, 1140412616, 18), (260218, 1140326887, 16), (269925, 1140308644, 15), (286108, 1140278322, 14), (362936, 1140135895, 9),
  (373486, 1140116531, 9), (381978, 1140100980, 8), (397680, 1140072302, 7), (406197, 1140056791, 7), (422345, 1140027463, 6), (437546, 1139999952,
  5), (454155, 1139970002, 4), (514709, 1139861756, 0)]),
  ([], [(634300, 1139652242, 25), (709376, 1139523528, 20), (796177, 1139377336, 15), (853886, 1139281662, 11), (995391, 1139052042, 3), (1003848,
  1139038539, 2), (1013408, 1139023302, 2), (1018521, 1139015167, 1)])]

theorem left55_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 363, nearZero⟩ .left 14 5 8 3 55 19 14 14 [(0, 13), (0, 14)] left55_0Hard left55_0Cuts 0
  2 = true := by decide +kernel

theorem left55_0Table : hardAll true 55 0 left55_0Hard = true := by decide +kernel

theorem left55_0Codes : codes true 55 0 left55_0Cuts = true := by decide +kernel

def left55_1Hard : List Nat := []

def left55_1Cuts : Marks := [([(23, .cols .cell .cell)], [(1054685, 1138957873, 31), (1061049, 1138947836, 31), (1129919, 1138840076, 27), (1141961, 1138821394, 26), (1216082,
  1138707433, 21), (1304928, 1138573130, 16), (1316958, 1138555135, 15), (1318886, 1138552254, 15), (1401267, 1138430256, 10), (1494973, 1138293958,
  4), (1514728, 1138265552, 3), (1548051, 1138217894, 1)]),
  ([], [(1754105, 1137930154, 20), (1783167, 1137890510, 19), (1808911, 1137855579, 17), (1847537, 1137803500, 15)])]

theorem left55_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 363, nearZero⟩ .left 14 5 8 3 55 19 14 14 [(0, 13), (0, 14)] left55_1Hard left55_1Cuts 2
  4 = true := by decide +kernel

theorem left55_1Table : hardAll true 55 0 left55_1Hard = true := by decide +kernel

theorem left55_1Codes : codes true 55 0 left55_1Cuts = true := by decide +kernel

def left55_2Hard : List Nat := []

def left55_2Cuts : Marks := [([], [(2164838, 1137390116, 27), (2169220, 1137384581, 27), (2379587, 1137124160, 14), (2521768, 1136953838, 6)]),
  ([], [(2701307, 1136745002, 27), (2768392, 1136668695, 23), (2864766, 1136560665, 17), (2911032, 1136509457, 14), (2979250, 1136434715, 10), (3108787,
  1136295228, 2)])]

theorem left55_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 363, nearZero⟩ .left 14 5 8 3 55 19 14 14 [(0, 14)] left55_2Hard left55_2Cuts 4 6 = true
  := by decide +kernel

theorem left55_2Table : hardAll true 55 0 left55_2Hard = true := by decide +kernel

theorem left55_2Codes : codes true 55 0 left55_2Cuts = true := by decide +kernel

def left55_3Hard : List Nat := []

def left55_3Cuts : Marks := [([], [(3435321, 1135957178, 14), (3631399, 1135763009, 2), (3641978, 1135752713, 1)]),
  ([], [(3694501, 1135701862, 30), (3721720, 1135675684, 28), (3773584, 1135626126, 25), (3798389, 1135602572, 24), (3828091, 1135574496, 22), (3864410,
  1135540349, 20), (3941690, 1135468360, 15), (3958484, 1135452835, 14), (4057690, 1135361979, 8), (4166141, 1135264300, 1)])]

theorem left55_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 363, nearZero⟩ .left 14 5 8 3 55 19 14 14 [(0, 14)] left55_3Hard left55_3Cuts 6 8 = true
  := by decide +kernel

theorem left55_3Table : hardAll true 55 0 left55_3Hard = true := by decide +kernel

theorem left55_3Codes : codes true 55 0 left55_3Cuts = true := by decide +kernel

end AsIf.Digamma
