import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run4, run5. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run4_28Hard : List Nat := []

def run4_28Cuts : Marks := [([], []),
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

theorem run4_28Sweep : Plane.slim ⟨100, 612, 246, 134, 10, 19, 752, byParts⟩ 4 2 33 10 9 4 4096 0 4 0 16 524235 524285 [(0, 0), (0, 1), (0, 2)] [(2,
  5), (1, 9), (0, 12)] run4_28Hard run4_28Cuts 0 16 = true := by decide +kernel

theorem run4_28Table : hardAll true 68 0 run4_28Hard = true := by decide +kernel

theorem run4_28Codes : codes true 68 0 run4_28Cuts = true := by decide +kernel

def run4_29Hard : List Nat := []

def run4_29Cuts : Marks := [([], []),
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

theorem run4_29Sweep : Plane.slim ⟨100, 612, 246, 134, 10, 19, 752, byParts⟩ 4 0 33 10 9 4 4096 0 4 0 16 524285 524288 [(0, 0)] [(0, 3)] run4_29Hard
  run4_29Cuts 0 16 = true := by decide +kernel

theorem run4_29Table : hardAll true 68 0 run4_29Hard = true := by decide +kernel

theorem run4_29Codes : codes true 68 0 run4_29Cuts = true := by decide +kernel

def run5_0Hard : List Nat := []

def run5_0Cuts : Marks := [([], []),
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

theorem run5_0Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 2 33 10 8 4 2048 0 5 0 32 1 55 [(0, 0), (0, 1), (0, 2)] [(0, 14), (1,
  8), (2, 6)] run5_0Hard run5_0Cuts 0 16 = true := by decide +kernel

theorem run5_0Table : hardAll true 69 0 run5_0Hard = true := by decide +kernel

theorem run5_0Codes : codes true 69 0 run5_0Cuts = true := by decide +kernel

def run5_1Hard : List Nat := []

def run5_1Cuts : Marks := [([], []),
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

theorem run5_1Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 6 33 10 8 4 2048 0 5 0 32 55 639 [(0, 2), (0, 3), (0, 4), (0, 5), (0,
  6)] [(2, 2), (3, 8), (4, 8), (5, 8), (6, 2)] run5_1Hard run5_1Cuts 0 16 = true := by decide +kernel

theorem run5_1Table : hardAll true 69 0 run5_1Hard = true := by decide +kernel

theorem run5_1Codes : codes true 69 0 run5_1Cuts = true := by decide +kernel

def run5_2Hard : List Nat := []

def run5_2Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(19, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3933229, 1132007981, 19)])]

theorem run5_2Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 9 33 10 8 4 2048 0 5 0 32 639 6143 [(0, 6), (0, 7), (0, 8), (0, 9)] [(6,
  6), (7, 8), (8, 8), (9, 4)] run5_2Hard run5_2Cuts 0 16 = true := by decide +kernel

theorem run5_2Table : hardAll true 69 0 run5_2Hard = true := by decide +kernel

theorem run5_2Codes : codes true 69 0 run5_2Cuts = true := by decide +kernel

def run5_3Hard : List Nat := [1057078, 2377184, 3686437]

def run5_3Cuts : Marks := [([], []),
  ([], []),
  ([], [(544596, 1099010290, 5)]),
  ([], []),
  ([], []),
  ([], [(1326696, 1100917568, 7)]),
  ([], []),
  ([(4, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([(13, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([(5, .cols (.cols .cell .cell) .cell), (15, .cols .cell .cell)], []),
  ([], [])]

theorem run5_3Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 11 33 10 8 4 2048 0 5 0 32 6143 30719 [(0, 9), (0, 10), (0, 11)] [(9,
  4), (10, 8), (11, 7)] run5_3Hard run5_3Cuts 0 16 = true := by decide +kernel

theorem run5_3Table : hardAll true 69 0 run5_3Hard = true := by decide +kernel

theorem run5_3Codes : codes true 69 0 run5_3Cuts = true := by decide +kernel

def run5_4Hard : List Nat := []

def run5_4Cuts : Marks := [([], []),
  ([], [(293467, 1094175800, 15)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1893794, 1089214402, 2)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run5_4Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 11 33 10 8 4 2048 0 5 0 32 30719 63487 [(0, 11)] [(11, 16)] run5_4Hard
  run5_4Cuts 0 16 = true := by decide +kernel

theorem run5_4Table : hardAll true 69 0 run5_4Hard = true := by decide +kernel

theorem run5_4Codes : codes true 69 0 run5_4Cuts = true := by decide +kernel

def run5_5Hard : List Nat := []

def run5_5Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(2431264, 1087212695, 11)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3479839, 1087404590, 11)]),
  ([], []),
  ([], [])]

theorem run5_5Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 11 33 10 8 4 2048 0 5 0 32 63487 96255 [(0, 11)] [(11, 16)] run5_5Hard
  run5_5Cuts 0 16 = true := by decide +kernel

theorem run5_5Table : hardAll true 69 0 run5_5Hard = true := by decide +kernel

theorem run5_5Codes : codes true 69 0 run5_5Cuts = true := by decide +kernel

def run5_6Hard : List Nat := []

def run5_6Cuts : Marks := [([], []),
  ([(6, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1941630, 1083460833, 10), (1961717, 1081513467, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3248527, 1084041875, 12)]),
  ([], []),
  ([], []),
  ([], [])]

theorem run5_6Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 11 33 10 8 4 2048 0 5 0 32 96255 129023 [(0, 9), (0, 10), (0, 11)] [(11,
  16)] run5_6Hard run5_6Cuts 0 16 = true := by decide +kernel

theorem run5_6Table : hardAll true 69 0 run5_6Hard = true := by decide +kernel

theorem run5_6Codes : codes true 69 0 run5_6Cuts = true := by decide +kernel

def run5_7Hard : List Nat := []

def run5_7Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1192707, 1078425076, 8)]),
  ([(6, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], [(2239189, 1079191888, 9)]),
  ([], []),
  ([], []),
  ([], [(3040100, 1077087292, 2)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run5_7Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 11 33 10 8 4 2048 0 5 0 32 129023 161791 [(0, 10), (0, 11)] [(11, 16)]
  run5_7Hard run5_7Cuts 0 16 = true := by decide +kernel

theorem run5_7Table : hardAll true 69 0 run5_7Hard = true := by decide +kernel

theorem run5_7Codes : codes true 69 0 run5_7Cuts = true := by decide +kernel

def run5_8Hard : List Nat := []

def run5_8Cuts : Marks := [([(3, .cols .cell (.cols .cell .cell))], [(181376, 1068204285, 5)]),
  ([], [(441930, 1069182376, 6)]),
  ([], [(715996, 1061481968, 0)]),
  ([], [(959205, 1072673976, 9), (973893, 1065947835, 2)]),
  ([], []),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([], [(2015153, 1070375716, 6)]),
  ([], [(2278939, 1069823933, 5), (2287604, 1065436579, 1)]),
  ([], [(2536161, 1072239656, 7), (2538707, 1071115507, 6)]),
  ([], []),
  ([], []),
  ([], [(3321797, 1073158900, 8)]),
  ([], []),
  ([], [(3846597, 1073302234, 7)]),
  ([], [])]

theorem run5_8Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 11 33 10 8 4 2048 0 5 0 32 161791 192511 [(0, 9), (0, 10), (0, 11)]
  [(11, 15)] run5_8Hard run5_8Cuts 0 16 = true := by decide +kernel

theorem run5_8Table : hardAll true 69 0 run5_8Hard = true := by decide +kernel

theorem run5_8Codes : codes true 69 0 run5_8Cuts = true := by decide +kernel

def run5_9Hard : List Nat := []

def run5_9Cuts : Marks := [([(1, .cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell))], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell))), (2, .cols .cell .cell), (3, .cols (.cols .cell .cell) .cell)], [(461938, 1041390761, 0)]),
  ([], [(721354, 1053148741, 1)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell))), (2, .cols .cell .cell)], [(984182, 1052327664, 1)]),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([], [(1503306, 1061852121, 3)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], [(1773011, 1048585029, 0)]),
  ([], [(2035193, 1049324048, 0)]),
  ([], []),
  ([], []),
  ([(1, .cols (.cols (.cols .cell .cell) .cell) .cell), (2, .cols .cell .cell)], [(2818874, 1058016183, 1)]),
  ([(2, .cols .cell .cell), (4, .cols (.cols .cell .cell) .cell)], []),
  ([], [(3339212, 1063628761, 3), (3341340, 1061069374, 2)]),
  ([], []),
  ([], [(3866295, 1060966450, 2)]),
  ([], [])]

theorem run5_9Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 11 33 10 8 4 2048 0 5 0 32 192511 200703 [(0, 7), (0, 8), (0, 9), (0,
  10), (0, 11)] [(11, 4)] run5_9Hard run5_9Cuts 0 16 = true := by decide +kernel

theorem run5_9Table : hardAll true 69 0 run5_9Hard = true := by decide +kernel

theorem run5_9Codes : codes true 69 0 run5_9Cuts = true := by decide +kernel

def run5_10Hard : List Nat := []

def run5_10Cuts : Marks := [([(1, .cols (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell (.cols .cell (.cols .cell (.cols (.cols (.cols .cell .cell) .cell)
  .cell)))) (.cols (.cols (.cols .cell .cell) (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) .cell))) (.cols (.cols (.cols (.cols
  .cell .cell) (.cols (.cols (.cols .cell .cell) (.cols .gone .cell)) (.cols (.cols .cell .cell) .cell))) (.cols (.cols (.cols (.cols .cell .cell)
  .cell) .cell) (.cols (.cols .cell .cell) .cell))) (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols .cell (.cols .cell .cell)))))))
  (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols .cell .cell)) .cell) (.cols (.cols .cell (.cols .cell .cell)) .cell)))
  (.cols (.cols .cell .cell) (.cols .cell .cell)))], [(200896, 1018606028, 0), (201010, 1011918089, 0), (201129, 993136786, 0), (201161, 932532522,
  0), (201164, 3111571095, 0), (201165, 3114772145, 0), (201292, 3157599749, 0)]),
  ([(1, .cols (.cols (.cols .cell .cell) (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) (.cols (.cols (.cols (.cols (.cols .cell
  .cell) (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell (.cols .cell .gone))) (.cols (.cols
  (.cols .gone .cell) (.cols .cell .cell)) (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell))) (.cols (.cols (.cols .cell .cell) .cell) (.cols
  (.cols .cell .cell) .cell))) (.cols .cell (.cols .cell .cell))))) (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols (.cols .cell
  .cell) .cell)) .cell))], [(463627, 991519404, 0), (463654, 942480498, 0), (463655, 3090690384, 0), (463657, 3110122768, 0), (463711, 3147686203, 0),
  (463762, 3155576714, 0), (464429, 3179843244, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols (.cols (.cols .cell (.cols .cell (.cols (.cols .cell .cell) (.cols (.cols
  .cell (.cols (.cols .cell .cell) (.cols .cell .gone))) (.cols (.cols (.cols .gone .cell) .cell) (.cols .cell .cell)))))) (.cols (.cols (.cols (.cols
  (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell .cell))) .cell) (.cols .cell .cell)) (.cols .cell .cell))) (.cols (.cols .cell .cell)
  .cell)) (.cols (.cols .cell .cell) .cell)))], [(726077, 1000474749, 0), (726129, 972732911, 0), (726134, 944440966, 0), (726135, 3088945051, 0),
  (726594, 3173174725, 0)]),
  ([(1, .cols (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)) (.cols (.cols .cell (.cols .cell (.cols (.cols (.cols (.cols .cell (.cols
  .cell .cell)) .cell) (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols (.cols .cell .cell) (.cols
  .cell .gone)) (.cols (.cols .gone .cell) (.cols .cell .cell)))))) (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) .cell) (.cols (.cols
  .cell .cell) .cell))))) (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell (.cols .cell .cell)))))],
  [(987337, 1037890285, 0), (987427, 1036876527, 0), (988351, 1018295184, 0), (988463, 1011193421, 0), (988600, 961638962, 0), (988601, 955056087, 0),
  (988602, 937191436, 0), (988603, 3095239215, 0), (988643, 3144120331, 0), (988683, 3152387287, 0), (989058, 3173182244, 0), (989157, 3175519669,
  0)]),
  ([(1, .cols .cell (.cols .cell (.cols (.cols .cell (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols (.cols .cell (.cols .cell (.cols
  .cell (.cols .cell .cell)))) (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell .gone))
  (.cols (.cols .gone .cell) (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell)))))))) (.cols (.cols (.cols (.cols
  (.cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell))) .cell) (.cols (.cols .cell .cell) .cell)) (.cols (.cols (.cols .cell .cell) .cell)
  .cell)) (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell)))))], [(1249947, 1036265181, 0), (1250732, 1021899196, 0), (1250739,
  1021573313, 0), (1251023, 994793848, 0), (1251058, 942754144, 0), (1251059, 3091049320, 0), (1251067, 3124976370, 0), (1251187, 3157822458, 0),
  (1251320, 3166444744, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)) (.cols .cell .cell))))], [(1513394, 1008631411,
  0)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], []),
  ([], []),
  ([(1, .cols .cell (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)))], []),
  ([(1, .cols .cell (.cols .cell .cell))], [(2824141, 1040527985, 0)]),
  ([(1, .cols (.cols .cell .cell) .cell)], [(3084352, 1050880333, 0), (3086332, 1041783228, 0)]),
  ([], [(3348026, 1045927706, 0)]),
  ([(1, .cols .cell .cell)], []),
  ([(1, .cols .cell (.cols .cell .cell))], [(3872311, 1048711108, 0)]),
  ([(1, .cols .cell .cell)], [(4133284, 1052780334, 0), (4134291, 1049891514, 0)])]

theorem run5_10Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 11 33 10 8 4 2048 0 5 0 32 200703 202751 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11)] [(11, 1)] run5_10Hard run5_10Cuts 0 16 = true := by decide +kernel

theorem run5_10Table : hardAll true 69 0 run5_10Hard = true := by decide +kernel

theorem run5_10Codes : codes true 69 0 run5_10Cuts = true := by decide +kernel

end AsIf.Digamma
