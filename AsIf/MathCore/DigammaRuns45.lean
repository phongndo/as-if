import AsIf.MathCore.DigammaCodes
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run13, run14. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run13_23Hard : List Nat := []

def run13_23Cuts : Marks := [([], [(6403251, 1097556906, 10)]),
  ([], []),
  ([], [(7054466, 1099471782, 13)]),
  ([(12, .cols .cell .cell)], []),
  ([], [(7485640, 1096925303, 9)]),
  ([], []),
  ([], []),
  ([], [(8387991, 1093405347, 1)])]

theorem run13_23Sweep : Plane.slim ⟨100, 306, 246, 134, 11, 10, 446, byParts⟩ 7 5 33 11 7 7 261151 0 13 8 8192 111 447 [(8, 3), (8, 4), (8, 5)] [(3,
  2), (4, 8), (5, 6)] run13_23Hard run13_23Cuts 24 32 = true := by decide +kernel

theorem run13_23Table : hardAll true 77 0 run13_23Hard = true := by decide +kernel

theorem run13_23Codes : codes true 77 0 run13_23Cuts = true := by decide +kernel

def run13_24Hard : List Nat := []

def run13_24Cuts : Marks := [([], []),
  ([], [(6619632, 1092350912, 11)]),
  ([(6, .cols .cell .cell)], []),
  ([], [(7165733, 1085650157, 0)]),
  ([], []),
  ([], []),
  ([], [(8124185, 1086374132, 1)]),
  ([], [])]

theorem run13_24Sweep : Plane.slim ⟨100, 306, 246, 134, 11, 10, 446, byParts⟩ 7 5 33 11 7 7 261151 0 13 8 8192 447 815 [(8, 4), (8, 5)] [(5, 10), (4,
  3)] run13_24Hard run13_24Cuts 24 32 = true := by decide +kernel

theorem run13_24Table : hardAll true 77 0 run13_24Hard = true := by decide +kernel

theorem run13_24Codes : codes true 77 0 run13_24Cuts = true := by decide +kernel

def run13_25Hard : List Nat := [7024495]

def run13_25Cuts : Marks := [([(1, .cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell))), (3, .cols (.cols (.cols .cell (.rows .cell (.rows .cell .cell))) .cell) .cell)],
  []),
  ([(2, .cols .cell .cell), (5, .cols (.cols .cell .cell) .cell)], [(6574900, 1084737743, 7), (6724452, 1080220113, 4)]),
  ([(1, .cols .cell (.cols (.cols .cell .cell) .cell)), (6, .cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell))], []),
  ([(1, .cols .cell (.cols (.cols .cell (.rows .cell (.rows .cell (.rows .cell .cell)))) (.cols .cell .cell))), (3, .cols .cell (.cols .cell .cell))],
  [(7095187, 1058343701, 0), (7211868, 1081809467, 5)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell))), (2, .cols .cell .cell)], [(7530376, 1069608846, 1)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell))), (3, .cols (.cols .cell (.cols (.rows .cell .cell) .cell)) (.cols .cell .cell))], [(7747427,
  1080684295, 4)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], [(7909263, 1065003284, 0)]),
  ([(1, .cols .cell (.cols .cell .cell)), (3, .cols .cell (.cols .cell .cell)), (6, .cols .cell .cell)], [(8341377, 1073953597, 2), (8366973,
  1075048272, 3)])]

theorem run13_25Sweep : Plane.slim ⟨100, 306, 246, 134, 11, 10, 446, byParts⟩ 7 4 33 11 7 7 261151 0 13 8 8192 815 919 [(5, 0), (6, 0), (7, 0), (8,
  0), (8, 1), (8, 2), (8, 3), (8, 4)] [(4, 5), (3, 3)] run13_25Hard run13_25Cuts 24 32 = true := by decide +kernel

theorem run13_25Table : hardAll true 77 0 run13_25Hard = true := by decide +kernel

theorem run13_25Codes : codes true 77 0 run13_25Cuts = true := by decide +kernel

def run13_26Hard : List Nat := [6845369]

def run13_26Cuts : Marks := [([(3, .cols (.cols .cell .cell) .cell), (4, .cols .cell .cell), (5, .cols (.cols (.cols .cell (.rows .cell (.rows .cell .cell))) (.cols (.rows .cell
  .cell) .cell)) (.cols .cell (.cols .cell .cell)))], [(6382489, 3171058440, 4), (6443928, 1032961072, 4), (6447001, 3168883485, 4), (6496153,
  3167107775, 4), (6529961, 3220408324, 2)]),
  ([(1, .cols .cell .cell), (3, .cols .cell .cell), (4, .cols (.cols .cell .cell) .cell), (5, .cols (.cols (.cols .cell (.rows .cell .cell)) (.cols
  (.rows (.rows .cell (.rows .cell (.rows .cell .cell))) (.rows (.rows .cell .cell) (.rows (.rows .cell .cell) .cell))) .cell)) (.cols .cell .cell))],
  [(6674329, 3158934009, 4), (6705048, 1035303277, 4)]),
  ([(4, .cols (.cols .cell (.cols .cell .cell)) .cell), (5, .cols (.cols (.cols .cell .cell) (.cols (.rows (.rows (.rows (.rows (.rows .cell (.rows
  .cell (.rows .cell (.rows .cell .cell)))) (.rows (.rows (.rows .cell .cell) .cell) (.rows .cell .cell))) (.rows (.rows (.rows .cell (.rows (.rows
  .cell .cell) .cell)) (.rows .gone (.rows .gone (.rows .gone .cell)))) (.rows (.rows (.rows .cell (.rows .cell .cell)) (.rows .cell .cell)) (.rows
  (.rows .cell .cell) (.rows .cell .cell))))) (.rows (.rows (.rows (.rows .cell .cell) (.rows (.rows (.rows .cell .cell) .cell) .cell)) (.rows .cell
  .cell)) (.rows .cell (.rows .cell .cell)))) (.rows (.rows (.rows .cell .cell) .cell) (.rows .cell .cell))) .cell)) (.cols (.cols .cell .cell)
  .cell))], [(6849433, 3124915361, 4), (6857625, 3109430968, 4), (6858649, 3104815794, 4), (6859673, 3096616899, 4), (6860697, 3057226201, 4),
  (6861721, 948372538, 4), (6862745, 956950859, 4), (6863769, 961564484, 4), (6864793, 965433860, 4), (6869913, 975021677, 4), (6877081, 982278620,
  4), (6964121, 1004364839, 4), (6968217, 1004937677, 4), (7023513, 1009644516, 4)]),
  ([(4, .cols .cell (.cols (.cols .cell .cell) .cell)), (5, .cols (.cols .cell (.cols (.rows (.rows (.rows (.rows .cell (.rows .cell (.rows (.rows .cell
  .cell) .cell))) .cell) (.rows .cell .cell)) (.rows .cell .cell)) .cell)) (.cols .cell .cell))], [(7128985, 1015994452, 4), (7193497, 1018221710, 4),
  (7196604, 3232150218, 0), (7205785, 1018644904, 4), (7217049, 1019032540, 4)]),
  ([(4, .cols .cell (.cols .cell .cell)), (5, .cols (.cols (.cols .cell (.rows (.rows .cell .cell) .cell)) (.cols (.rows .cell .cell) (.rows (.rows
  .cell (.rows .cell .cell)) .cell))) (.cols (.cols .cell .cell) (.cols .cell .cell)))], [(7524271, 3224285066, 1), (7529370, 3178030012, 4),
  (7574424, 1041503375, 4)]),
  ([(2, .cols .cell .cell), (3, .cols .cell .cell), (4, .cols .cell .cell), (5, .cols (.cols (.cols (.rows .cell (.rows (.rows (.rows .cell .cell)
  .cell) .cell)) .cell) (.cols (.rows .cell .cell) .cell)) (.cols (.cols .cell .cell) .cell))], [(7710647, 3229885103, 0), (7841689, 1031756091, 4)]),
  ([(4, .cols (.cols (.cols .cell .cell) .cell) .cell), (5, .cols (.cols .cell (.cols .cell (.rows .cell (.rows (.rows .cell .cell) .cell)))) (.cols
  (.cols .cell .cell) .cell))], [(8033206, 3229264242, 1)]),
  ([(4, .cols (.cols (.cols .cell .cell) .cell) .cell), (5, .cols (.cols .cell (.cols .cell (.rows .cell (.rows (.rows .cell .cell) (.rows (.rows .cell
  .cell) .cell))))) (.cols (.cols (.rows (.rows .cell .cell) .cell) .cell) .cell))], [(8194970, 3163174638, 4), (8210329, 1034791737, 4), (8279984,
  3224766913, 1), (8350618, 3153510551, 4)])]

theorem run13_26Sweep : Plane.slim ⟨100, 306, 246, 134, 11, 10, 446, byParts⟩ 7 3 33 11 7 7 261151 0 13 8 8192 919 959 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (8, 1), (8, 2), (8, 3)] [(3, 5)] run13_26Hard run13_26Cuts 24 32 = true := by decide +kernel

theorem run13_26Table : hardAll true 77 0 run13_26Hard = true := by decide +kernel

theorem run13_26Codes : codes true 77 0 run13_26Cuts = true := by decide +kernel

def run13_27Hard : List Nat := []

def run13_27Cuts : Marks := [([], [(6496229, 3252816302, 20)]),
  ([], []),
  ([], [(6899692, 3257276712, 17)]),
  ([(20, .cols .cell .cell)], []),
  ([], [(7596999, 3238134443, 29)]),
  ([], []),
  ([], []),
  ([(26, .cols .cell .cell)], [(8162280, 3255015577, 19), (8369091, 3235669649, 30)])]

theorem run13_27Sweep : Plane.slim ⟨100, 306, 246, 134, 11, 10, 446, byParts⟩ 7 2 33 11 7 7 261151 0 13 8 8192 959 1024 [(8, 0), (8, 1), (8, 2)] [(2,
  8), (1, 9), (0, 15)] run13_27Hard run13_27Cuts 24 32 = true := by decide +kernel

theorem run13_27Table : hardAll true 77 0 run13_27Hard = true := by decide +kernel

theorem run13_27Codes : codes true 77 0 run13_27Cuts = true := by decide +kernel

def run14_0Hard : List Nat := []

def run14_0Cuts : Marks := [([], [(27652, 1124707970, 34)]),
  ([], [(390669, 1111765984, 25), (442392, 1106737564, 16)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1728021, 1107856525, 17)]),
  ([], [])]

theorem run14_0Sweep : Plane.slim ⟨100, 272, 246, 134, 10, 9, 412, byParts⟩ 7 2 33 10 6 7 261647 0 14 9 16384 1 71 [(9, 0), (9, 1), (9, 2)] [(0, 20),
  (1, 11), (2, 7)] run14_0Hard run14_0Cuts 0 8 = true := by decide +kernel

theorem run14_0Table : hardAll true 78 0 run14_0Hard = true := by decide +kernel

theorem run14_0Codes : codes true 78 0 run14_0Cuts = true := by decide +kernel

def run14_1Hard : List Nat := [1010774]

def run14_1Cuts : Marks := [([], []),
  ([], []),
  ([(1, .cols .cell .cell)], []),
  ([], [(889449, 1096796797, 11)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run14_1Sweep : Plane.slim ⟨100, 272, 246, 134, 10, 9, 412, byParts⟩ 7 4 33 10 6 7 261647 0 14 9 16384 71 223 [(9, 2), (9, 3), (9, 4)] [(2, 4),
  (3, 11), (4, 3)] run14_1Hard run14_1Cuts 0 8 = true := by decide +kernel

theorem run14_1Table : hardAll true 78 0 run14_1Hard = true := by decide +kernel

theorem run14_1Codes : codes true 78 0 run14_1Cuts = true := by decide +kernel

def run14_2Hard : List Nat := []

def run14_2Cuts : Marks := [([], []),
  ([], [(415092, 1088510872, 4)]),
  ([], [(619256, 1092542423, 14)]),
  ([], [(981391, 1086396516, 0)]),
  ([], []),
  ([], [(1340298, 1086952701, 1)]),
  ([], []),
  ([], [])]

theorem run14_2Sweep : Plane.slim ⟨100, 272, 246, 134, 10, 9, 412, byParts⟩ 7 4 33 10 6 7 261647 0 14 9 16384 223 407 [(9, 3), (9, 4)] [(4, 7), (3,
  9)] run14_2Hard run14_2Cuts 0 8 = true := by decide +kernel

theorem run14_2Table : hardAll true 78 0 run14_2Hard = true := by decide +kernel

theorem run14_2Codes : codes true 78 0 run14_2Cuts = true := by decide +kernel

def run14_3Hard : List Nat := [1584570]

def run14_3Cuts : Marks := [([(1, .cols .cell .cell)], [(234433, 1073798733, 2)]),
  ([], []),
  ([(1, .cols .cell (.cols .cell .cell))], [(591782, 1083543442, 9), (611781, 1069371160, 1)]),
  ([], [(921545, 1062926300, 0)]),
  ([(1, .cols .cell .cell)], []),
  ([], [(1314760, 1065936410, 0), (1327024, 1082019039, 6)]),
  ([(2, .cols (.cols .cell .cell) .cell)], [(1573829, 1070223033, 1), (1721799, 1067681871, 0), (1789385, 1064421485, 0)]),
  ([], [(1841063, 1083668208, 8)])]

theorem run14_3Sweep : Plane.slim ⟨100, 272, 246, 134, 10, 9, 412, byParts⟩ 7 3 33 10 6 7 261647 0 14 9 16384 407 459 [(9, 0), (9, 1), (9, 2), (9, 3)]
  [(3, 2), (2, 9)] run14_3Hard run14_3Cuts 0 8 = true := by decide +kernel

theorem run14_3Table : hardAll true 78 0 run14_3Hard = true := by decide +kernel

theorem run14_3Codes : codes true 78 0 run14_3Cuts = true := by decide +kernel

def run14_4Hard : List Nat := [44493, 45005, 159693, 1987534, 2022862, 2026958]

def run14_4Cuts : Marks := [([(1, .cols .cell .cell), (2, .cols .cell (.cols (.rows (.rows (.rows (.rows (.rows .cell (.rows .cell (.rows .cell .cell))) (.rows (.rows .cell
  .cell) .cell)) (.rows (.rows (.rows (.rows .cell (.rows .cell .cell)) (.rows (.rows .cell .cell) (.rows .cell (.rows .cell .cell)))) (.rows (.rows
  (.rows .cell .gone) .gone) (.rows (.rows .gone (.rows .cell .cell)) (.rows .cell (.rows .cell .cell))))) (.rows (.rows (.rows (.rows .cell .cell)
  (.rows .cell .cell)) (.rows (.rows .cell .cell) .cell)) (.rows (.rows .cell (.rows .cell (.rows .cell .cell))) (.rows (.rows .cell .cell) .cell)))))
  (.rows (.rows (.rows (.rows .cell .cell) (.rows .cell (.rows .cell .cell))) (.rows (.rows .cell .cell) .cell)) (.rows (.rows .cell (.rows (.rows
  .cell (.rows .cell .cell)) (.rows .cell .cell))) (.rows .cell .cell)))) (.rows (.rows (.rows .cell .cell) (.rows (.rows .cell .cell) .cell)) (.rows
  .cell .cell))) .cell))], [(22477, 3140064449, 1), (35789, 3129205607, 1), (41933, 3113309663, 1), (42445, 3110272570, 1), (42957, 3106099635, 1),
  (43469, 3100068948, 1), (43981, 3088051831, 1), (45517, 958070295, 1), (46029, 962241710, 1), (47053, 967636850, 1), (48077, 971807379, 1), (50125,
  976612724, 1), (55757, 984770756, 1), (73165, 996157914, 1), (75725, 997457065, 1), (84941, 1000187555, 1), (88013, 1000965939, 1), (97741,
  1003428962, 1), (108493, 1006147968, 1), (200142, 3191967393, 1), (218573, 1017616308, 1), (228813, 1018254628, 1)]),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols .cell (.cols (.rows (.rows (.rows .cell .cell) (.rows (.rows .cell .cell) .cell)) (.rows .cell
  .cell)) .cell))], [(280525, 1021466596, 1), (498637, 1029108361, 1), (518093, 1029695361, 1)]),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols (.cols .cell .cell) (.cols (.rows (.rows (.rows .cell .cell) .cell) (.rows .cell .cell)) (.rows
  .cell .cell)))], [(715729, 3209547937, 0)]),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols (.cols (.rows .cell (.rows .cell (.rows (.rows .cell (.rows (.rows .cell (.rows .cell .cell))
  .cell)) .cell))) .cell) (.cols (.rows .cell .cell) (.rows .cell .cell)))], [(947665, 3209125896, 0)]),
  ([(1, .cols (.cols .cell .cell) (.cols .cell .cell)), (2, .cols .cell (.cols (.rows (.rows .cell .cell) (.rows (.rows .cell .cell) .cell)) .cell))],
  [(1165773, 1040168342, 1), (1228237, 1040615168, 1)]),
  ([(1, .cols (.cols .cell (.rows (.rows .cell (.rows (.rows (.rows .cell (.rows .cell .cell)) .cell) .cell)) .cell)) (.cols .cell .cell)), (2, .cols
  .cell (.cols .cell (.rows .cell (.rows .cell .cell))))], []),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols .cell (.cols .cell (.rows (.rows .cell .cell) (.rows (.rows .cell .cell) (.rows .cell (.rows .cell
  (.rows (.rows .cell (.rows .cell (.rows .cell .cell))) .cell)))))))], [(1574860, 1052481741, 1), (1597388, 1052557522, 1), (1703374, 3169007819, 1),
  (1742285, 1044109652, 1), (1796049, 3207666732, 0)]),
  ([(1, .cols (.cols .cell .cell) (.cols .cell .cell)), (2, .cols .cell (.cols .cell (.rows (.rows (.rows .cell .cell) (.rows (.rows .cell (.rows .cell
  .cell)) (.rows .cell (.rows (.rows .cell .cell) .cell)))) (.rows (.rows (.rows (.rows (.rows (.rows .cell .cell) .cell) (.rows (.rows .cell (.rows
  .cell .cell)) (.rows .cell (.rows .cell (.rows .cell .cell))))) (.rows (.rows (.rows (.rows .cell .cell) .gone) (.rows .gone (.rows .gone (.rows
  .cell .cell)))) (.rows (.rows (.rows .cell (.rows .cell .cell)) (.rows .cell .cell)) (.rows .cell .cell)))) (.rows (.rows (.rows (.rows .cell .cell)
  .cell) (.rows .cell .cell)) (.rows .cell (.rows .cell (.rows .cell .cell))))) (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell) (.rows (.rows
  .cell (.rows .cell .cell)) (.rows .cell .cell)))))))], [(1879502, 3156933299, 1), (1887694, 3156077020, 1), (1908174, 3153762002, 1), (1918414,
  3151627475, 1), (1930190, 3149175388, 1), (1931726, 3148855758, 1), (1941968, 3202573378, 0), (1943502, 3146406832, 1), (1951182, 3143894421, 1),
  (1970638, 3134301676, 1), (1974222, 3131330395, 1), (1975758, 3130057303, 1), (1976270, 3129632980, 1), (1978318, 3126921019, 1), (1980366,
  3123527532, 1), (1980878, 3122679265, 1), (1982414, 3119707255, 1), (1983950, 3114618909, 1), (1984462, 3112922962, 1), (1984974, 3110280627, 1),
  (1985486, 3106889066, 1), (1985998, 3103210384, 1), (1986510, 3096427932, 1), (1987022, 3080782809, 1), (1988046, 950449257, 1), (1988558,
  956765842, 1), (1989070, 960156231, 1), (1989582, 963546454, 1), (1990094, 965813214, 1), (1990606, 967508158, 1), (1991630, 970897795, 1),
  (1992142, 972592489, 1), (1994702, 977071614, 1), (1995726, 978765764, 1), (1996750, 980459747, 1), (2016718, 993659425, 1), (2059214, 1004704270,
  1)])]

theorem run14_4Sweep : Plane.slim ⟨100, 272, 246, 134, 10, 9, 412, byParts⟩ 7 1 33 10 6 7 261647 0 14 9 16384 459 467 [(0, 0), (1, 0), (2, 0), (3, 0),
  (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (9, 1)] [(2, 2)] run14_4Hard run14_4Cuts 0 8 = true := by decide +kernel

theorem run14_4Table : hardAll true 78 0 run14_4Hard = true := by decide +kernel

theorem run14_4Codes1 : codes true 78 0 (someMarks 0 12 run14_4Cuts) = true := by decide +kernel

theorem run14_4Codes2 : codes true 78 0 (someMarks 12 37 run14_4Cuts) = true := by decide +kernel

theorem run14_4Codes : codes true 78 0 run14_4Cuts = true := codes_whole (codes_join run14_4Codes1 run14_4Codes2) (by decide +kernel)

def run14_5Hard : List Nat := [593887]

def run14_5Cuts : Marks := [([], [(171499, 3244841017, 20)]),
  ([], []),
  ([], []),
  ([], [(1033707, 3244740389, 20)]),
  ([], []),
  ([], []),
  ([(33, .cols .cell .cell)], [(1691091, 3214509671, 32)]),
  ([(33, .cols .cell .cell)], [])]

theorem run14_5Sweep : Plane.slim ⟨100, 272, 246, 134, 10, 9, 412, byParts⟩ 7 1 33 10 6 7 261647 0 14 9 16384 467 512 [(9, 0), (9, 1)] [(1, 12), (0,
  21)] run14_5Hard run14_5Cuts 0 8 = true := by decide +kernel

theorem run14_5Table : hardAll true 78 0 run14_5Hard = true := by decide +kernel

theorem run14_5Codes : codes true 78 0 run14_5Cuts = true := by decide +kernel

end AsIf.Digamma
