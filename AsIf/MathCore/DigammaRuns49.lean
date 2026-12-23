import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run15, run16. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run15_19Hard : List Nat := [6467568]

def run15_19Cuts : Marks := [([(4, .cols .cell .cell), (5, .cols .cell .cell), (6, .cols .cell .cell)], [(6341865, 1040320353, 5), (6460139, 3212017205, 4)]),
  ([(6, .cols (.rows .cell .cell) .cell)], [(6756329, 1042182471, 5), (6783727, 3228984532, 2)]),
  ([(4, .cols .cell .cell), (5, .cols .cell .cell), (6, .cols .cell .cell), (12, .cols .cell .cell)], [(6873064, 1059300718, 6)]),
  ([(4, .cols .cell .cell), (5, .cols .cell .cell), (6, .cols .cell .cell)], [(7116777, 1043760931, 5), (7298029, 3222087294, 3)]),
  ([(5, .cols .cell .cell), (6, .cols .cell .cell)], [(7367914, 3198564873, 5), (7483881, 1045331265, 5), (7516393, 1045468583, 5), (7529707,
  3210850277, 4), (7568366, 3225209684, 3)]),
  ([(3, .cols .cell .cell), (5, .cols .cell .cell), (6, .cols .cell .cell)], [(7676394, 3197914301, 5), (7682281, 1046164893, 5), (7856863, 1080995346,
  10)]),
  ([(5, .cols .cell .cell), (6, .cols .cell (.rows .cell .cell))], [(7869157, 1073129245, 7), (7929065, 1047187575, 5), (7976170, 3197293944, 5),
  (7978224, 3231141341, 2), (8006634, 3197231539, 5), (8019434, 3197205352, 5)]),
  ([(5, .cols .cell .cell), (6, .cols (.rows .cell (.rows (.rows (.rows .cell (.rows .cell .cell)) (.rows .cell .cell)) .cell)) .cell), (8, .cols .cell
  .cell)], [(8215786, 3196806199, 5)])]

theorem run15_19Sweep : Plane.slim ⟨100, 238, 282, 152, 11, 8, 378, byParts⟩ 8 2 33 11 7 8 261895 0 15 10 32768 199 243 [(5, 0), (6, 0), (8, 0), (9,
  0), (10, 0), (10, 1), (10, 2)] [(2, 6), (1, 9), (0, 2)] run15_19Hard run15_19Cuts 24 32 = true := by decide +kernel

theorem run15_19Table : hardAll true 79 0 run15_19Hard = true := by decide +kernel

theorem run15_19Codes : codes true 79 0 run15_19Cuts = true := by decide +kernel

def run15_20Hard : List Nat := []

def run15_20Cuts : Marks := [([], [(6424826, 3254582592, 5)]),
  ([], []),
  ([], [(6985716, 3240284239, 11)]),
  ([], [(7308788, 3240262434, 11)]),
  ([], [(7391731, 3238522628, 12), (7411443, 3238521319, 12), (7498486, 3244750811, 9)]),
  ([], []),
  ([], []),
  ([], [])]

theorem run15_20Sweep : Plane.slim ⟨100, 238, 282, 152, 11, 8, 378, byParts⟩ 8 0 33 11 7 8 261895 0 15 10 32768 243 256 [(10, 0)] [(0, 13)]
  run15_20Hard run15_20Cuts 24 32 = true := by decide +kernel

theorem run15_20Table : hardAll true 79 0 run15_20Hard = true := by decide +kernel

theorem run15_20Codes : codes true 79 0 run15_20Cuts = true := by decide +kernel

def run16_0Hard : List Nat := []

def run16_0Cuts : Marks := [([], []),
  ([], [(414345, 1103693728, 4)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1976076, 1101874245, 1)])]

theorem run16_0Sweep : Plane.slim ⟨100, 204, 246, 134, 11, 7, 344, byParts⟩ 7 1 33 11 7 7 262023 0 16 11 65536 1 15 [(11, 0), (11, 1)] [(0, 12), (1,
  1)] run16_0Hard run16_0Cuts 0 8 = true := by decide +kernel

theorem run16_0Table : hardAll true 80 0 run16_0Hard = true := by decide +kernel

theorem run16_0Codes : codes true 80 0 run16_0Cuts = true := by decide +kernel

def run16_1Hard : List Nat := []

def run16_1Cuts : Marks := [([], [(45337, 1098442574, 2)]),
  ([], [(391444, 1099439002, 5), (434209, 1096948776, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(2044575, 1097448235, 0)])]

theorem run16_1Sweep : Plane.slim ⟨100, 204, 246, 134, 11, 7, 344, byParts⟩ 7 2 33 11 7 7 262023 0 16 11 65536 15 35 [(11, 1), (11, 2)] [(1, 6), (2,
  2)] run16_1Hard run16_1Cuts 0 8 = true := by decide +kernel

theorem run16_1Table : hardAll true 80 0 run16_1Hard = true := by decide +kernel

theorem run16_1Codes : codes true 80 0 run16_1Cuts = true := by decide +kernel

def run16_2Hard : List Nat := []

def run16_2Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1063088, 1095249136, 1), (1080374, 1094711704, 0)]),
  ([], []),
  ([], []),
  ([(2, .cols .cell .cell)], [])]

theorem run16_2Sweep : Plane.slim ⟨100, 204, 246, 134, 11, 7, 344, byParts⟩ 7 2 33 11 7 7 262023 0 16 11 65536 35 55 [(11, 1), (11, 2)] [(2, 5)]
  run16_2Hard run16_2Cuts 0 8 = true := by decide +kernel

theorem run16_2Table : hardAll true 80 0 run16_2Hard = true := by decide +kernel

theorem run16_2Codes : codes true 80 0 run16_2Cuts = true := by decide +kernel

def run16_3Hard : List Nat := []

def run16_3Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run16_3Sweep : Plane.slim ⟨100, 204, 246, 134, 11, 7, 344, byParts⟩ 7 3 33 11 7 7 262023 0 16 11 65536 55 79 [(11, 2), (11, 3)] [(3, 2), (2,
  2)] run16_3Hard run16_3Cuts 0 8 = true := by decide +kernel

theorem run16_3Table : hardAll true 80 0 run16_3Hard = true := by decide +kernel

theorem run16_3Codes : codes true 80 0 run16_3Cuts = true := by decide +kernel

def run16_4Hard : List Nat := []

def run16_4Cuts : Marks := [([], [(82770, 1092211775, 5)]),
  ([], []),
  ([(2, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run16_4Sweep : Plane.slim ⟨100, 204, 246, 134, 11, 7, 344, byParts⟩ 7 2 33 11 7 7 262023 0 16 11 65536 79 101 [(11, 0), (11, 1), (11, 2)] [(2,
  5), (1, 1)] run16_4Hard run16_4Cuts 0 8 = true := by decide +kernel

theorem run16_4Table : hardAll true 80 0 run16_4Hard = true := by decide +kernel

theorem run16_4Codes : codes true 80 0 run16_4Cuts = true := by decide +kernel

def run16_5Hard : List Nat := [1868146, 1998194]

def run16_5Cuts : Marks := [([], [(134768, 1080124820, 3)]),
  ([], [(297968, 1080204370, 3), (424944, 1080265235, 3), (443380, 1061753239, 0)]),
  ([(4, .cols .cell .cell)], [(526068, 1061909580, 0), (745577, 1086774353, 6)]),
  ([(4, .cols .cell .cell)], [(971506, 1075502514, 2)]),
  ([(4, .cols .cell .cell)], [(1112554, 1086269099, 6)]),
  ([], [(1547761, 1078420216, 2)]),
  ([], [(1732840, 1087533572, 7), (1800168, 1087547475, 7)]),
  ([], [(1991406, 1083516710, 4), (2009971, 1072025673, 1)])]

theorem run16_5Sweep : Plane.slim ⟨100, 204, 246, 134, 11, 7, 344, byParts⟩ 7 1 33 11 7 7 262023 0 16 11 65536 101 117 [(11, 0), (11, 1)] [(1, 7), (0,
  2)] run16_5Hard run16_5Cuts 0 8 = true := by decide +kernel

theorem run16_5Table : hardAll true 80 0 run16_5Hard = true := by decide +kernel

theorem run16_5Codes : codes true 80 0 run16_5Cuts = true := by decide +kernel

def run16_6Hard : List Nat := []

def run16_6Cuts : Marks := [([(9, .rows (.rows .cell (.rows .cell (.rows (.rows (.rows (.rows .cell .cell) .cell) (.rows .cell .cell)) (.rows .cell .cell)))) (.rows (.rows
  (.rows .cell .cell) .cell) .cell))], []),
  ([(9, .rows (.rows .cell .cell) .cell)], [(272117, 3194715526, 8), (303605, 3194471981, 8), (351093, 3194106348, 8), (364661, 3194002245, 8), (367995,
  3244648630, 2), (394491, 3244645462, 2), (430453, 3193499726, 8), (432374, 3216203381, 7)]),
  ([], [(660085, 3191774711, 8), (717045, 3191353598, 8)]),
  ([(9, .rows (.rows .cell .cell) .cell)], [(788853, 3190826451, 8), (816757, 3190622719, 8), (903285, 3189994864, 8), (913782, 3215757630, 7), (964853,
  3189551671, 8)]),
  ([(9, .rows .cell (.rows (.rows .cell .cell) (.rows (.rows (.rows .cell .cell) .cell) .cell)))], [(1203318, 3215500517, 7), (1286389, 3186895974,
  8)]),
  ([(9, .rows (.rows .cell .cell) (.rows .cell .cell))], [(1337593, 3235626897, 4), (1408245, 3185216079, 8), (1428853, 3184934046, 8), (1486581,
  3184147144, 8), (1505781, 3183886443, 8), (1508085, 3183855194, 8)]),
  ([(9, .rows .cell .cell)], [(1643381, 3182032766, 8), (1704693, 3181214976, 8), (1723637, 3180963303, 8)]),
  ([(9, .rows (.rows (.rows .cell (.rows .cell .cell)) (.rows .cell .cell)) (.rows .cell .cell))], [(1840373, 3179422774, 8), (1882101, 3178470298, 8),
  (1903093, 3177922214, 8), (1956725, 3176526988, 8), (1982965, 3175846992, 8), (1989109, 3175688022, 8)])]

theorem run16_6Sweep : Plane.slim ⟨100, 204, 246, 134, 11, 7, 344, byParts⟩ 7 0 33 11 7 7 262023 0 16 11 65536 117 126 [(4, 0), (5, 0), (6, 0), (7,
  0), (8, 0), (9, 0), (10, 0), (11, 0)] [(0, 9)] run16_6Hard run16_6Cuts 0 8 = true := by decide +kernel

theorem run16_6Table : hardAll true 80 0 run16_6Hard = true := by decide +kernel

theorem run16_6Codes : codes true 80 0 run16_6Cuts = true := by decide +kernel

def run16_7Hard : List Nat := []

def run16_7Cuts : Marks := [([], [(133503, 3270098045, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1284735, 3270081438, 0)]),
  ([], []),
  ([], []),
  ([], [])]

theorem run16_7Sweep : Plane.slim ⟨100, 204, 246, 134, 11, 7, 344, byParts⟩ 7 0 33 11 7 7 262023 0 16 11 65536 126 128 [(11, 0)] [(0, 2)] run16_7Hard
  run16_7Cuts 0 8 = true := by decide +kernel

theorem run16_7Table : hardAll true 80 0 run16_7Hard = true := by decide +kernel

theorem run16_7Codes : codes true 80 0 run16_7Cuts = true := by decide +kernel

def run16_8Hard : List Nat := []

def run16_8Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run16_8Sweep : Plane.slim ⟨100, 204, 246, 134, 11, 7, 344, byParts⟩ 7 1 33 11 7 7 262023 0 16 11 65536 1 15 [(11, 0), (11, 1)] [(0, 12), (1,
  1)] run16_8Hard run16_8Cuts 8 16 = true := by decide +kernel

theorem run16_8Table : hardAll true 80 0 run16_8Hard = true := by decide +kernel

theorem run16_8Codes : codes true 80 0 run16_8Cuts = true := by decide +kernel

def run16_9Hard : List Nat := [2623643]

def run16_9Cuts : Marks := [([(1, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3207440, 1100479792, 6)]),
  ([], []),
  ([(1, .cols .cell .cell), (2, .cols .cell .cell)], []),
  ([(1, .cols .cell .cell)], [(4034461, 1097990164, 0)])]

theorem run16_9Sweep : Plane.slim ⟨100, 204, 246, 134, 11, 7, 344, byParts⟩ 7 2 33 11 7 7 262023 0 16 11 65536 15 31 [(11, 0), (11, 1), (11, 2)] [(1,
  6), (2, 1)] run16_9Hard run16_9Cuts 8 16 = true := by decide +kernel

theorem run16_9Table : hardAll true 80 0 run16_9Hard = true := by decide +kernel

theorem run16_9Codes : codes true 80 0 run16_9Cuts = true := by decide +kernel

def run16_10Hard : List Nat := []

def run16_10Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [(2908979, 1095159951, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run16_10Sweep : Plane.slim ⟨100, 204, 246, 134, 11, 7, 344, byParts⟩ 7 2 33 11 7 7 262023 0 16 11 65536 31 55 [(11, 2)] [(2, 6)] run16_10Hard
  run16_10Cuts 8 16 = true := by decide +kernel

theorem run16_10Table : hardAll true 80 0 run16_10Hard = true := by decide +kernel

theorem run16_10Codes : codes true 80 0 run16_10Cuts = true := by decide +kernel

def run16_11Hard : List Nat := []

def run16_11Cuts : Marks := [([], []),
  ([], []),
  ([(2, .cols .cell .cell)], [(2652735, 1094128505, 1)]),
  ([(3, .cols .cell (.cols .cell .cell))], [(3041220, 1093759446, 1)]),
  ([], []),
  ([], []),
  ([], [(3743434, 1093321262, 0), (3817537, 1094071934, 1)]),
  ([], [])]

theorem run16_11Sweep : Plane.slim ⟨100, 204, 246, 134, 11, 7, 344, byParts⟩ 7 3 33 11 7 7 262023 0 16 11 65536 55 75 [(11, 1), (11, 2), (11, 3)] [(3,
  2), (2, 1)] run16_11Hard run16_11Cuts 8 16 = true := by decide +kernel

theorem run16_11Table : hardAll true 80 0 run16_11Hard = true := by decide +kernel

theorem run16_11Codes : codes true 80 0 run16_11Cuts = true := by decide +kernel

end AsIf.Digamma
