import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run12, run13. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run12_41Hard : List Nat := [8085356]

def run12_41Cuts : Marks := [([(14, .cols .cell .cell), (15, .cols .cell .cell)], [(6307634, 3208307954, 14)]),
  ([(15, .cols .cell .cell)], []),
  ([(15, .cols .cell .cell)], []),
  ([(14, .cols (.cols .cell .cell) .cell), (15, .cols (.cols .cell .cell) .cell)], []),
  ([(13, .cols (.cols .cell .cell) .cell), (14, .cols .cell .cell), (15, .cols .cell .cell)], []),
  ([(15, .cols .cell .cell)], [(7040869, 3229689018, 11)]),
  ([(14, .cols (.cols .cell .cell) .cell), (15, .cols .cell (.cols (.cols .cell .cell) .cell))], []),
  ([(14, .cols .cell .cell), (15, .cols (.cols .cell .cell) .cell)], [(7337915, 3248815567, 0)]),
  ([(15, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell)], []),
  ([(15, .cols (.cols .cell .cell) .cell)], []),
  ([(14, .cols (.cols .cell .cell) .cell), (15, .cols .cell (.cols .cell (.cols .cell .cell)))], []),
  ([(12, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell), (15, .cols (.cols .cell .cell) .cell)], []),
  ([(15, .cols (.cols (.cols .cell .cell) .cell) .cell)], []),
  ([(14, .cols .cell .cell), (15, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(8026037, 3247543132, 2), (8107905, 3235753184, 8)]),
  ([(12, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell), (13, .cols (.cols .cell .cell) .cell), (15, .cols (.cols .cell .cell) (.cols
  (.cols .cell (.cols .cell .cell)) .cell))], []),
  ([(14, .cols .cell .cell), (15, .cols .cell .cell)], [(8292144, 3204524227, 14)])]

theorem run12_41Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 4 33 10 6 7 129087 0 12 6 4096 1839 1983 [(6, 0), (6, 1), (6, 2), (6,
  3), (6, 4)] [(4, 4), (3, 9), (2, 2)] run12_41Hard run12_41Cuts 48 64 = true := by decide +kernel

theorem run12_41Table : hardAll true 76 0 run12_41Hard = true := by decide +kernel

theorem run12_41Codes : codes true 76 0 run12_41Cuts = true := by decide +kernel

def run12_42Hard : List Nat := [7266257]

def run12_42Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7950326, 3276000424, 2)]),
  ([], []),
  ([], []),
  ([], [])]

theorem run12_42Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 2 33 10 6 7 129087 0 12 6 4096 1983 2041 [(6, 0), (6, 1), (6, 2)] [(2,
  7), (1, 10), (0, 10)] run12_42Hard run12_42Cuts 48 64 = true := by decide +kernel

theorem run12_42Table : hardAll true 76 0 run12_42Hard = true := by decide +kernel

theorem run12_42Codes : codes true 76 0 run12_42Cuts = true := by decide +kernel

def run12_43Hard : List Nat := []

def run12_43Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run12_43Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 0 33 10 6 7 129087 0 12 6 4096 2041 2048 [(6, 0)] [(0, 7)]
  run12_43Hard run12_43Cuts 48 64 = true := by decide +kernel

theorem run12_43Table : hardAll true 76 0 run12_43Hard = true := by decide +kernel

theorem run12_43Codes : codes true 76 0 run12_43Cuts = true := by decide +kernel

def run13_0Hard : List Nat := []

def run13_0Cuts : Marks := [([], []),
  ([], [(292968, 1100247223, 0), (378899, 1115393578, 19)]),
  ([(11, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run13_0Sweep : Plane.slim ⟨100, 306, 246, 134, 11, 10, 446, byParts⟩ 7 3 33 11 7 7 261151 0 13 8 8192 1 111 [(8, 0), (8, 1), (8, 2), (8, 3)]
  [(0, 14), (1, 8), (2, 8), (3, 6)] run13_0Hard run13_0Cuts 0 8 = true := by decide +kernel

theorem run13_0Table : hardAll true 77 0 run13_0Hard = true := by decide +kernel

theorem run13_0Codes : codes true 77 0 run13_0Cuts = true := by decide +kernel

def run13_1Hard : List Nat := []

def run13_1Cuts : Marks := [([], [(80157, 1094343702, 5)]),
  ([], [(322778, 1095786852, 8)]),
  ([], []),
  ([], [(813477, 1092620522, 0)]),
  ([], []),
  ([], [(1492209, 1095363041, 6)]),
  ([], []),
  ([], [])]

theorem run13_1Sweep : Plane.slim ⟨100, 306, 246, 134, 11, 10, 446, byParts⟩ 7 5 33 11 7 7 261151 0 13 8 8192 111 447 [(8, 3), (8, 4), (8, 5)] [(3,
  2), (4, 8), (5, 6)] run13_1Hard run13_1Cuts 0 8 = true := by decide +kernel

theorem run13_1Table : hardAll true 77 0 run13_1Hard = true := by decide +kernel

theorem run13_1Codes : codes true 77 0 run13_1Cuts = true := by decide +kernel

def run13_2Hard : List Nat := [1461987]

def run13_2Cuts : Marks := [([], []),
  ([(7, .cols (.cols .cell (.cols (.cols (.rows .cell .cell) .cell) .cell)) .cell)], []),
  ([], [(621282, 1087314081, 2)]),
  ([(7, .cols (.cols .cell .cell) .cell)], [(862871, 1089553499, 5), (1011462, 1086042408, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run13_2Sweep : Plane.slim ⟨100, 306, 246, 134, 11, 10, 446, byParts⟩ 7 5 33 11 7 7 261151 0 13 8 8192 447 799 [(7, 1), (8, 1), (8, 2), (8, 3),
  (8, 4), (8, 5)] [(5, 10), (4, 2)] run13_2Hard run13_2Cuts 0 8 = true := by decide +kernel

theorem run13_2Table : hardAll true 77 0 run13_2Hard = true := by decide +kernel

theorem run13_2Codes : codes true 77 0 run13_2Cuts = true := by decide +kernel

def run13_3Hard : List Nat := []

def run13_3Cuts : Marks := [([(1, .cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell .cell))), (2, .cols .cell (.cols .cell .cell))], [(202580, 1080639274, 4)]),
  ([], [(404348, 1071470752, 2), (444274, 1075056325, 2)]),
  ([(2, .cols .cell .cell), (5, .cols .cell .cell)], []),
  ([(1, .cols (.cols .cell .cell) (.cols .cell (.cols .cell (.rows (.rows .cell .cell) .cell)))), (3, .cols .cell .cell)], [(919399, 1077605139, 3),
  (969598, 1070936508, 2)]),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) .cell), (2, .cols .cell .cell)], [(1052541, 1071542764, 2)]),
  ([(2, .cols .cell .cell), (3, .cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)), (6, .cols .cell (.cols .cell (.cols .cell .cell)))], []),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) .cell), (2, .cols .cell .cell)], [(1598319, 1076239166, 2)]),
  ([(1, .cols .cell (.cols .cell .cell))], [(1944396, 1082384081, 5)])]

theorem run13_3Sweep : Plane.slim ⟨100, 306, 246, 134, 11, 10, 446, byParts⟩ 7 4 33 11 7 7 261151 0 13 8 8192 799 911 [(6, 0), (7, 0), (8, 0), (8, 1),
  (8, 2), (8, 3), (8, 4)] [(4, 6), (3, 2)] run13_3Hard run13_3Cuts 0 8 = true := by decide +kernel

theorem run13_3Table : hardAll true 77 0 run13_3Hard = true := by decide +kernel

theorem run13_3Codes : codes true 77 0 run13_3Cuts = true := by decide +kernel

def run13_4Hard : List Nat := []

def run13_4Cuts : Marks := [([(1, .cols (.cols .cell (.cols .cell (.rows (.rows (.rows .cell .cell) .cell) (.rows .cell .cell)))) (.cols (.cols (.rows (.rows .cell (.rows .cell
  .cell)) (.rows (.rows .cell .cell) (.rows (.rows (.rows (.rows .cell .cell) .cell) (.rows .cell (.rows .cell (.rows .cell (.rows .cell .cell)))))
  (.rows (.rows .cell (.rows .cell .cell)) (.rows (.rows .cell (.rows .cell (.rows .cell .cell))) (.rows (.rows .cell (.rows .cell .gone)) .gone))))))
  (.rows .cell .cell)) (.cols .cell .cell)))], [(11152, 1047377406, 0), (48019, 3167529507, 0), (236433, 1043405067, 0), (246675, 3135259261, 0),
  (257939, 3117785774, 0), (258963, 3113717074, 0), (259987, 3107124144, 0), (261011, 3092988412, 0), (262035, 948608478, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell (.rows .cell .cell))) (.cols (.cols (.rows (.rows (.rows (.rows (.rows (.rows (.rows .gone (.rows .gone .cell))
  (.rows .cell (.rows .cell .cell))) (.rows (.rows .cell .cell) .cell)) (.rows (.rows (.rows .cell .cell) .cell) .cell)) (.rows (.rows (.rows (.rows
  (.rows .cell .cell) .cell) .cell) .cell) .cell)) (.rows .cell .cell)) (.rows (.rows .cell (.rows .cell .cell)) (.rows .cell .cell))) (.rows .cell
  (.rows .cell (.rows .cell (.rows (.rows .cell .cell) .cell))))) (.cols .cell .cell)))], [(263059, 960588443, 0), (264083, 966705474, 0), (265107,
  970771285, 0), (268179, 978022181, 0), (269203, 980054124, 0), (287635, 994441676, 0), (288659, 994948522, 0), (312211, 1002416938, 0), (321427,
  1004690238, 0), (346003, 1008686797, 0), (428943, 1052430691, 0), (470931, 1019478016, 0), (510867, 1021892483, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell (.rows .cell (.rows .cell .cell)))) (.cols (.cols (.rows (.rows .cell (.rows .cell .cell)) (.rows .cell .cell))
  (.rows (.rows .cell .cell) (.rows .cell .cell))) (.cols (.rows .cell (.rows .cell .cell)) .cell)))], [(550805, 3189299551, 0), (568211, 1024375352,
  0), (573334, 3195409784, 0), (635795, 1026393124, 0), (751507, 1029812963, 0), (762772, 3171615219, 0), (765845, 3187704429, 0)]),
  ([(1, .cols (.cols .cell .cell) (.cols (.cols (.rows (.rows (.rows .cell (.rows (.rows (.rows .cell .cell) .cell) .cell)) .cell) .cell) (.rows (.rows
  .cell .cell) (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell) (.rows (.rows .cell (.rows (.rows .cell (.rows (.rows .cell .cell) .cell))
  .cell)) (.rows .cell (.rows .cell (.rows (.rows (.rows .cell .cell) .cell) .cell))))))) (.cols .cell .cell)))], [(848785, 1048007799, 0), (850837,
  3186497529, 0), (867220, 3166244157, 0), (893843, 1032879779, 0), (1012628, 3152376958, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) (.cols (.cols (.rows .cell .cell) (.rows (.rows (.rows (.rows (.rows .cell .cell) (.rows (.rows .cell
  (.rows (.rows .cell .cell) .cell)) (.rows (.rows (.rows .cell .cell) (.rows .cell .gone)) (.rows .gone (.rows .gone .cell))))) (.rows (.rows (.rows
  (.rows .cell (.rows .cell .cell)) (.rows .cell .cell)) (.rows (.rows .cell .cell) .cell)) (.rows .cell .cell))) (.rows (.rows .cell .cell) .cell))
  (.rows (.rows (.rows .cell .cell) .cell) .cell))) (.cols .cell .cell)))], [(1060756, 3136852315, 0), (1061779, 1035286181, 0), (1074068, 3120569669,
  0), (1077140, 3106676223, 0), (1078164, 3094005678, 0), (1079188, 945478671, 0), (1080212, 958930127, 0), (1083284, 972955055, 0), (1106836,
  994214523, 0), (1108884, 995140721, 0), (1128338, 1044159710, 0), (1288083, 1038462181, 0), (1300371, 1038632501, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) (.cols (.cols (.rows .cell (.rows (.rows .cell .cell) .cell)) (.rows (.rows .cell .cell) .cell)) (.cols
  (.rows (.rows (.rows .cell (.rows .cell .cell)) (.rows (.rows .cell .cell) .cell)) .cell) .cell)))], [(1365907, 1039537241, 0), (1465237,
  3176431702, 0), (1572756, 1028676172, 0)]),
  ([(1, .cols .cell (.cols (.cols .cell (.rows (.rows .cell (.rows .cell .cell)) (.rows (.rows .cell .cell) .cell))) (.cols (.rows (.rows .cell (.rows
  .cell (.rows .cell .cell))) (.rows .cell .cell)) .cell)))], [(1682324, 1031612504, 0)])]

theorem run13_4Sweep : Plane.slim ⟨100, 306, 246, 134, 11, 10, 446, byParts⟩ 7 2 33 11 7 7 261151 0 13 8 8192 911 919 [(0, 0), (1, 0), (2, 0), (3, 0),
  (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (8, 1), (8, 2)] [(3, 1)] run13_4Hard run13_4Cuts 0 7 = true := by decide +kernel

theorem run13_4Table : hardAll true 77 0 run13_4Hard = true := by decide +kernel

theorem run13_4Codes : codes true 77 0 run13_4Cuts = true := by decide +kernel

def run13_5Hard : List Nat := []

def run13_5Cuts : Marks := [([(1, .cols (.cols .cell (.cols .cell (.rows (.rows (.rows .cell .cell) .cell) .cell))) (.cols (.cols .cell (.rows .cell .cell)) (.cols (.rows (.rows
  (.rows (.rows .cell .cell) .cell) (.rows .cell (.rows (.rows .cell .cell) (.rows (.rows (.rows .cell .cell) .cell) .cell)))) (.rows (.rows (.rows
  (.rows (.rows (.rows .cell (.rows .cell .cell)) (.rows .cell .cell)) (.rows .cell (.rows (.rows .cell .cell) .cell))) (.rows (.rows (.rows .cell
  (.rows .cell .cell)) .gone) (.rows (.rows (.rows .gone .cell) .cell) (.rows (.rows .cell .cell) .cell)))) (.rows (.rows (.rows (.rows .cell .cell)
  .cell) (.rows .cell (.rows .cell .cell))) (.rows (.rows .cell .cell) .cell))) (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell) (.rows (.rows
  (.rows .cell .cell) (.rows .cell .cell)) (.rows .cell .cell))))) .cell)))], [(1846165, 3160709741, 0), (1923989, 3151036242, 0), (1972117,
  3135356330, 0), (1974165, 3133658614, 0), (1984405, 3121399332, 0), (1986453, 3115453664, 0), (1987477, 3111951940, 0), (1988501, 3105170789, 0),
  (1989525, 3090594957, 0), (1990549, 946278919, 0), (1991573, 958477706, 0), (1994645, 971750524, 0), (1999765, 980883443, 0), (2002837, 983714963,
  0), (2006933, 987100028, 0)])]

theorem run13_5Sweep : Plane.slim ⟨100, 306, 246, 134, 11, 10, 446, byParts⟩ 7 1 33 11 7 7 261151 0 13 8 8192 911 919 [(0, 0), (1, 0), (2, 0), (3, 0),
  (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (8, 1)] [(3, 1)] run13_5Hard run13_5Cuts 7 8 = true := by decide +kernel

theorem run13_5Table : hardAll true 77 0 run13_5Hard = true := by decide +kernel

theorem run13_5Codes : codes true 77 0 run13_5Cuts = true := by decide +kernel

def run13_6Hard : List Nat := []

def run13_6Cuts : Marks := [([(23, .cols .cell .cell), (24, .cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell)))], [(171990, 3245567743, 13)]),
  ([(22, .cols (.cols .cell .cell) .cell), (23, .cols .cell .cell), (24, .cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell .cell)))],
  [(294842, 3232460894, 19), (343023, 3259794619, 2)]),
  ([(23, .cols (.cols .cell .cell) .cell), (24, .cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell))], [(708504, 3201686211, 23), (748456,
  3222298472, 21)]),
  ([(20, .cols .cell .cell), (21, .cols .cell (.cols .cell .cell)), (22, .cols (.cols .cell .cell) .cell), (23, .cols .cell .cell), (24, .cols (.cols
  (.cols .cell .cell) (.cols .cell .cell)) .cell)], [(804813, 3240951001, 15), (963517, 3233699377, 19)]),
  ([(20, .cols .cell .cell), (23, .cols .cell .cell), (24, .cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell))], [(1062897, 3261880914, 1)]),
  ([(22, .cols .cell .cell), (23, .cols .cell .cell), (24, .cols (.cols .cell .cell) .cell)], [(1339292, 3208770069, 23), (1516454, 3220470601, 22)]),
  ([(12, .cols .cell .cell), (21, .cols .cell .cell), (23, .cols .cell .cell), (24, .cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell))],
  [(1685400, 3198263788, 23), (1693597, 3209960174, 23)]),
  ([(23, .cols .cell .cell), (24, .cols (.cols .cell .cell) (.cols .cell .cell))], [(1882014, 3211475205, 23), (1913751, 3192450704, 23), (2064290,
  3215848060, 22)])]

theorem run13_6Sweep : Plane.slim ⟨100, 306, 246, 134, 11, 10, 446, byParts⟩ 7 3 33 11 7 7 261151 0 13 8 8192 919 1011 [(8, 0), (8, 1), (8, 2), (8,
  3)] [(3, 5), (2, 8), (1, 9), (0, 2)] run13_6Hard run13_6Cuts 0 8 = true := by decide +kernel

theorem run13_6Table : hardAll true 77 0 run13_6Hard = true := by decide +kernel

theorem run13_6Codes : codes true 77 0 run13_6Cuts = true := by decide +kernel

def run13_7Hard : List Nat := []

def run13_7Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run13_7Sweep : Plane.slim ⟨100, 306, 246, 134, 11, 10, 446, byParts⟩ 7 0 33 11 7 7 261151 0 13 8 8192 1011 1024 [(8, 0)] [(0, 13)] run13_7Hard
  run13_7Cuts 0 8 = true := by decide +kernel

theorem run13_7Table : hardAll true 77 0 run13_7Hard = true := by decide +kernel

theorem run13_7Codes : codes true 77 0 run13_7Cuts = true := by decide +kernel

def run13_8Hard : List Nat := []

def run13_8Cuts : Marks := [([], [(2341936, 1106476310, 9)]),
  ([], []),
  ([], []),
  ([(6, .cols .cell (.cols .cell .cell)), (11, .cols .cell .cell)], []),
  ([(9, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([], [(3688504, 1104926913, 7)]),
  ([], [])]

theorem run13_8Sweep : Plane.slim ⟨100, 306, 246, 134, 11, 10, 446, byParts⟩ 7 3 33 11 7 7 261151 0 13 8 8192 1 111 [(8, 0), (8, 1), (8, 2), (8, 3)]
  [(0, 14), (1, 8), (2, 8), (3, 6)] run13_8Hard run13_8Cuts 8 16 = true := by decide +kernel

theorem run13_8Table : hardAll true 77 0 run13_8Hard = true := by decide +kernel

theorem run13_8Codes : codes true 77 0 run13_8Cuts = true := by decide +kernel

def run13_9Hard : List Nat := []

def run13_9Cuts : Marks := [([(12, .cols (.cols .cell .cell) .cell)], []),
  ([(11, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], [(3360042, 1094470782, 3)]),
  ([], []),
  ([(13, .cols .cell .cell)], [(3799447, 1093070310, 0)]),
  ([(2, .cols .cell .cell)], [])]

theorem run13_9Sweep : Plane.slim ⟨100, 306, 246, 134, 11, 10, 446, byParts⟩ 7 5 33 11 7 7 261151 0 13 8 8192 111 415 [(8, 2), (8, 3), (8, 4), (8, 5)]
  [(3, 2), (4, 8), (5, 5)] run13_9Hard run13_9Cuts 8 16 = true := by decide +kernel

theorem run13_9Table : hardAll true 77 0 run13_9Hard = true := by decide +kernel

theorem run13_9Codes : codes true 77 0 run13_9Cuts = true := by decide +kernel

end AsIf.Digamma
