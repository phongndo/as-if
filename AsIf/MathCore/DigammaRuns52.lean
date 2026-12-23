import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run17, run18. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run17_16Hard : List Nat := [6839314, 6978833]

def run17_16Cuts : Marks := [([], []),
  ([(7, .cols .cell .cell)], []),
  ([], [(6610263, 1096653699, 2)]),
  ([], []),
  ([], [(6865303, 1096671380, 2)]),
  ([], []),
  ([], []),
  ([(7, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(7, .cols .cell .cell)], []),
  ([], [])]

theorem run17_16Sweep : Plane.slim ⟨100, 170, 200, 111, 10, 6, 310, byParts⟩ 6 1 33 10 5 6 131009 0 17 11 131072 13 29 [(11, 0), (11, 1)] [(0, 2), (1,
  7)] run17_16Hard run17_16Cuts 48 64 = true := by decide +kernel

theorem run17_16Table : hardAll true 81 0 run17_16Hard = true := by decide +kernel

theorem run17_16Codes : codes true 81 0 run17_16Cuts = true := by decide +kernel

def run17_17Hard : List Nat := []

def run17_17Cuts : Marks := [([], [(6299883, 1093099267, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(6851805, 1095601060, 7)]),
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

theorem run17_17Sweep : Plane.slim ⟨100, 170, 200, 111, 10, 6, 310, byParts⟩ 6 1 33 10 5 6 131009 0 17 11 131072 29 45 [(11, 1)] [(1, 8)] run17_17Hard
  run17_17Cuts 48 64 = true := by decide +kernel

theorem run17_17Table : hardAll true 81 0 run17_17Hard = true := by decide +kernel

theorem run17_17Codes : codes true 81 0 run17_17Cuts = true := by decide +kernel

def run17_18Hard : List Nat := [6486128]

def run17_18Cuts : Marks := [([], []),
  ([], []),
  ([], [(6613108, 1089812443, 5)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7636078, 1092461550, 10)]),
  ([], [(7770358, 1087502492, 3)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(8303160, 1083990751, 1)])]

theorem run17_18Sweep : Plane.slim ⟨100, 170, 200, 111, 10, 6, 310, byParts⟩ 6 1 33 10 5 6 131009 0 17 11 131072 45 58 [(11, 0), (11, 1)] [(1, 2), (0,
  9)] run17_18Hard run17_18Cuts 48 64 = true := by decide +kernel

theorem run17_18Table : hardAll true 81 0 run17_18Hard = true := by decide +kernel

theorem run17_18Codes : codes true 81 0 run17_18Cuts = true := by decide +kernel

def run17_19Hard : List Nat := []

def run17_19Cuts : Marks := [([], [(6391614, 3248251054, 1), (6412411, 3192074405, 4)]),
  ([], [(6498618, 1073744718, 5)]),
  ([(5, .rows .cell .cell)], [(6579067, 3191322999, 4), (6662331, 3190950713, 4), (6678971, 3190876559, 4)]),
  ([], [(6705403, 3190758939, 4), (6760507, 3190514390, 4), (6811706, 1073832013, 5)]),
  ([], [(6824315, 3190232321, 4), (6944380, 3227127767, 3)]),
  ([], [(6994427, 3189486071, 4), (6996539, 3189476859, 4)]),
  ([], [(7201083, 3188590534, 4)]),
  ([], [(7237757, 3238813561, 2), (7279163, 3188255263, 4), (7334971, 3188016649, 4)]),
  ([(5, .rows (.rows (.rows .cell .cell) .cell) (.rows (.rows .cell (.rows .cell .cell)) .cell))], [(7355579, 3187928750, 4), (7364475, 3187890842, 4),
  (7365179, 3187887844, 4), (7431227, 3187543114, 4), (7464123, 3187264310, 4)]),
  ([(5, .rows (.rows .cell .cell) .cell)], [(7477755, 3187148945, 4), (7519547, 3186795880, 4), (7531707, 3186693325, 4), (7565627, 3186407664, 4)]),
  ([(5, .rows (.rows .cell .cell) .cell)], [(7602363, 3186098973, 4), (7604155, 3186083932, 4), (7635003, 3185825293, 4), (7689851, 3185366659, 4)]),
  ([], [(7745595, 3184902131, 4)]),
  ([], [(7905915, 3183575041, 4), (7969402, 1074139881, 5)]),
  ([(5, .rows .cell (.rows .cell .cell))], [(8021371, 3182627388, 4), (8034875, 3182516984, 4), (8091195, 3182057508, 4), (8098043, 3182001746, 4),
  (8109243, 3181910598, 4)]),
  ([(5, .rows .cell (.rows .cell .cell))], [(8165115, 3181456822, 4), (8177275, 3181358266, 4), (8220987, 3181004576, 4), (8224379, 3180977169, 4),
  (8253691, 3180740563, 4), (8254139, 3180736950, 4)]),
  ([(5, .rows .cell .cell)], [(8266299, 3180638921, 4), (8316731, 3180233117, 4), (8380091, 3179725020, 4)])]

theorem run17_19Sweep : Plane.slim ⟨100, 170, 200, 111, 10, 6, 310, byParts⟩ 6 0 33 10 5 6 131009 0 17 11 131072 58 64 [(7, 0), (8, 0), (9, 0), (10,
  0), (11, 0)] [(0, 6)] run17_19Hard run17_19Cuts 48 64 = true := by decide +kernel

theorem run17_19Table : hardAll true 81 0 run17_19Hard = true := by decide +kernel

theorem run17_19Codes : codes true 81 0 run17_19Cuts = true := by decide +kernel

def run18_0Hard : List Nat := []

def run18_0Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1116999, 1099132935, 1)]),
  ([], []),
  ([], [(1717921, 1110588807, 7)]),
  ([], [])]

theorem run18_0Sweep : Plane.slim ⟨100, 136, 246, 134, 10, 5, 276, byParts⟩ 7 0 33 10 6 7 262113 0 18 13 262144 1 9 [(13, 0)] [(0, 8)] run18_0Hard
  run18_0Cuts 0 8 = true := by decide +kernel

theorem run18_0Table : hardAll true 82 0 run18_0Hard = true := by decide +kernel

theorem run18_0Codes : codes true 82 0 run18_0Cuts = true := by decide +kernel

def run18_1Hard : List Nat := [407918, 1854989]

def run18_1Cuts : Marks := [([], []),
  ([], [(264622, 1095900973, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1768810, 1097614885, 4)]),
  ([], [])]

theorem run18_1Sweep : Plane.slim ⟨100, 136, 246, 134, 10, 5, 276, byParts⟩ 7 1 33 10 6 7 262113 0 18 13 262144 9 17 [(13, 0), (13, 1)] [(0, 4), (1,
  2)] run18_1Hard run18_1Cuts 0 8 = true := by decide +kernel

theorem run18_1Table : hardAll true 82 0 run18_1Hard = true := by decide +kernel

theorem run18_1Codes : codes true 82 0 run18_1Cuts = true := by decide +kernel

def run18_2Hard : List Nat := [1215313, 1288081, 1395921, 1729490]

def run18_2Cuts : Marks := [([], []),
  ([], [(335991, 1092550850, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run18_2Sweep : Plane.slim ⟨100, 136, 246, 134, 10, 5, 276, byParts⟩ 7 1 33 10 6 7 262113 0 18 13 262144 17 24 [(13, 0), (13, 1)] [(1, 1), (0,
  5)] run18_2Hard run18_2Cuts 0 8 = true := by decide +kernel

theorem run18_2Table : hardAll true 82 0 run18_2Hard = true := by decide +kernel

theorem run18_2Codes : codes true 82 0 run18_2Cuts = true := by decide +kernel

def run18_3Hard : List Nat := []

def run18_3Cuts : Marks := [([], [(134591, 3248176265, 0), (260600, 1091951029, 7)]),
  ([], [(438526, 3226536493, 1)]),
  ([], [(557758, 3226480218, 1), (756668, 1084182576, 3)]),
  ([], [(992959, 3248125957, 0)]),
  ([], []),
  ([], [(1342687, 3248106767, 0)]),
  ([], [(1648827, 1087957560, 4)]),
  ([], [(1954174, 3225871871, 1)])]

theorem run18_3Sweep : Plane.slim ⟨100, 136, 246, 134, 10, 5, 276, byParts⟩ 7 0 33 10 6 7 262113 0 18 13 262144 24 32 [(13, 0)] [(0, 8)] run18_3Hard
  run18_3Cuts 0 8 = true := by decide +kernel

theorem run18_3Table : hardAll true 82 0 run18_3Hard = true := by decide +kernel

theorem run18_3Codes : codes true 82 0 run18_3Cuts = true := by decide +kernel

def run18_4Hard : List Nat := []

def run18_4Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(4122849, 1110644765, 7)])]

theorem run18_4Sweep : Plane.slim ⟨100, 136, 246, 134, 10, 5, 276, byParts⟩ 7 0 33 10 6 7 262113 0 18 13 262144 1 9 [(13, 0)] [(0, 8)] run18_4Hard
  run18_4Cuts 8 16 = true := by decide +kernel

theorem run18_4Table : hardAll true 82 0 run18_4Hard = true := by decide +kernel

theorem run18_4Codes : codes true 82 0 run18_4Cuts = true := by decide +kernel

def run18_5Hard : List Nat := [2392846, 2937453, 3090862, 3202671, 3386319, 3522862, 3614190]

def run18_5Cuts : Marks := [([], [(2244873, 1098165280, 5), (2286636, 1096830413, 2)]),
  ([], []),
  ([], []),
  ([], [(3098634, 1097743894, 4)]),
  ([], []),
  ([], []),
  ([], [(3843405, 1096607937, 1)]),
  ([], [])]

theorem run18_5Sweep : Plane.slim ⟨100, 136, 246, 134, 10, 5, 276, byParts⟩ 7 1 33 10 6 7 262113 0 18 13 262144 9 17 [(13, 0), (13, 1)] [(0, 4), (1,
  2)] run18_5Hard run18_5Cuts 8 16 = true := by decide +kernel

theorem run18_5Table : hardAll true 82 0 run18_5Hard = true := by decide +kernel

theorem run18_5Codes : codes true 82 0 run18_5Cuts = true := by decide +kernel

def run18_6Hard : List Nat := [2648817, 3618354, 3696177, 3944082]

def run18_6Cuts : Marks := [([], [(2120790, 1093248380, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3726706, 1094943344, 5), (3758166, 1093400207, 1), (3817909, 1093845678, 2)]),
  ([], [])]

theorem run18_6Sweep : Plane.slim ⟨100, 136, 246, 134, 10, 5, 276, byParts⟩ 7 1 33 10 6 7 262113 0 18 13 262144 17 24 [(13, 0), (13, 1)] [(1, 1), (0,
  5)] run18_6Hard run18_6Cuts 8 16 = true := by decide +kernel

theorem run18_6Table : hardAll true 82 0 run18_6Hard = true := by decide +kernel

theorem run18_6Codes : codes true 82 0 run18_6Cuts = true := by decide +kernel

def run18_7Hard : List Nat := []

def run18_7Cuts : Marks := [([(5, .rows .cell (.rows .cell .cell))], [(2262395, 1088081990, 3)]),
  ([], [(2477406, 3225664878, 0)]),
  ([], []),
  ([], [(2944349, 1075507827, 1)]),
  ([], [(3221278, 3225387144, 0), (3296541, 1075636189, 1), (3381149, 1075666449, 1), (3398078, 3225323752, 0)]),
  ([], [(3614974, 3225247271, 0), (3630206, 3225241953, 0)]),
  ([], [(3811707, 1088366798, 3)]),
  ([], [])]

theorem run18_7Sweep : Plane.slim ⟨100, 136, 246, 134, 10, 5, 276, byParts⟩ 7 0 33 10 6 7 262113 0 18 13 262144 24 31 [(11, 0), (12, 0), (13, 0)] [(0,
  7)] run18_7Hard run18_7Cuts 8 16 = true := by decide +kernel

theorem run18_7Table : hardAll true 82 0 run18_7Hard = true := by decide +kernel

theorem run18_7Codes : codes true 82 0 run18_7Cuts = true := by decide +kernel

def run18_8Hard : List Nat := []

def run18_8Cuts : Marks := [([], []),
  ([], []),
  ([], [(2622591, 3248041983, 0)]),
  ([], []),
  ([], [(3160895, 3248016959, 0)]),
  ([], []),
  ([], []),
  ([], [(4050911, 3247978039, 0)])]

theorem run18_8Sweep : Plane.slim ⟨100, 136, 246, 134, 10, 5, 276, byParts⟩ 7 0 33 10 6 7 262113 0 18 13 262144 31 32 [(13, 0)] [(0, 1)] run18_8Hard
  run18_8Cuts 8 16 = true := by decide +kernel

theorem run18_8Table : hardAll true 82 0 run18_8Hard = true := by decide +kernel

theorem run18_8Codes : codes true 82 0 run18_8Cuts = true := by decide +kernel

def run18_9Hard : List Nat := []

def run18_9Cuts : Marks := [([], []),
  ([], [(4642657, 1110655436, 7)]),
  ([], [(4949187, 1102733284, 5)]),
  ([], []),
  ([], [(5478375, 1099330921, 1)]),
  ([], []),
  ([], []),
  ([], [])]

theorem run18_9Sweep : Plane.slim ⟨100, 136, 246, 134, 10, 5, 276, byParts⟩ 7 0 33 10 6 7 262113 0 18 13 262144 1 9 [(13, 0)] [(0, 8)] run18_9Hard
  run18_9Cuts 16 24 = true := by decide +kernel

theorem run18_9Table : hardAll true 82 0 run18_9Hard = true := by decide +kernel

theorem run18_9Codes : codes true 82 0 run18_9Cuts = true := by decide +kernel

def run18_10Hard : List Nat := [4581935, 4594125, 4760911, 5162640, 5212398, 5296462, 5600269, 6133104, 6139088, 6148301]

def run18_10Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [(4996141, 1096702371, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run18_10Sweep : Plane.slim ⟨100, 136, 246, 134, 10, 5, 276, byParts⟩ 7 1 33 10 6 7 262113 0 18 13 262144 9 17 [(13, 0), (13, 1)] [(0, 4), (1,
  2)] run18_10Hard run18_10Cuts 16 24 = true := by decide +kernel

theorem run18_10Table : hardAll true 82 0 run18_10Hard = true := by decide +kernel

theorem run18_10Codes : codes true 82 0 run18_10Cuts = true := by decide +kernel

end AsIf.Digamma
