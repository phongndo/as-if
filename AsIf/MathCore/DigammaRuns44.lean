import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run13. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run13_10Hard : List Nat := []

def run13_10Cuts : Marks := [([], []),
  ([(4, .cols .cell .cell)], [(2389681, 1089188391, 3), (2570987, 1087410031, 1)]),
  ([], [(2775613, 1091255037, 7)]),
  ([], [(3009030, 1091839883, 8)]),
  ([], [(3347180, 1087517609, 1), (3391961, 1092331221, 10)]),
  ([], []),
  ([], []),
  ([], [])]

theorem run13_10Sweep : Plane.slim ⟨100, 306, 246, 134, 11, 10, 446, byParts⟩ 7 5 33 11 7 7 261151 0 13 8 8192 415 783 [(8, 4), (8, 5)] [(5, 11), (4,
  1)] run13_10Hard run13_10Cuts 8 16 = true := by decide +kernel

theorem run13_10Table : hardAll true 77 0 run13_10Hard = true := by decide +kernel

theorem run13_10Codes : codes true 77 0 run13_10Cuts = true := by decide +kernel

def run13_11Hard : List Nat := []

def run13_11Cuts : Marks := [([], []),
  ([(3, .cols .cell (.cols .cell .cell))], [(2602891, 1063813619, 0), (2605929, 1077903579, 3)]),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols (.cols .cell (.cols .cell (.rows .cell .cell))) .cell), (3, .cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))), (4, .cols .cell
  .cell)], []),
  ([(3, .cols .cell (.cols .cell .cell))], []),
  ([], [(3429260, 1063708613, 0), (3466110, 1072920085, 2)]),
  ([(1, .cols .cell (.cols (.cols .cell .cell) .cell)), (3, .cols .cell .cell), (5, .cols .cell (.cols (.cols .cell .cell) .cell))], [(3842952,
  1067398589, 0), (3880829, 1073740757, 2), (3892097, 1071571930, 1)]),
  ([], [])]

theorem run13_11Sweep : Plane.slim ⟨100, 306, 246, 134, 11, 10, 446, byParts⟩ 7 4 33 11 7 7 261151 0 13 8 8192 783 911 [(7, 0), (8, 0), (8, 1), (8,
  2), (8, 3), (8, 4)] [(4, 7), (3, 2)] run13_11Hard run13_11Cuts 8 16 = true := by decide +kernel

theorem run13_11Table : hardAll true 77 0 run13_11Hard = true := by decide +kernel

theorem run13_11Codes : codes true 77 0 run13_11Cuts = true := by decide +kernel

def run13_12Hard : List Nat := []

def run13_12Cuts : Marks := [([(1, .cols .cell (.cols (.cols .cell (.rows .cell (.rows .cell (.rows .cell (.rows (.rows .cell (.rows .cell (.rows (.rows .cell .cell) .cell)))
  .cell))))) (.cols (.rows (.rows (.rows (.rows .cell .cell) .cell) (.rows .cell .cell)) (.rows .cell (.rows (.rows .cell .cell) .cell))) (.rows .cell
  (.rows .cell .cell)))))], [(2127765, 1012405035, 0), (2205589, 1017671471, 0), (2281365, 1021497638, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols (.rows (.rows .cell .cell) .cell) .cell)))], [(2400150, 3177217685, 0)]),
  ([(1, .cols (.cols (.cols .cell (.rows .cell .cell)) .cell) (.cols .cell (.cols .cell (.rows .cell (.rows .cell .cell)))))], [(2632597, 1031147479,
  0), (2716566, 3168023233, 0), (2855830, 3160160377, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols (.rows .cell .cell) (.rows (.rows (.rows .cell .cell) (.rows (.rows .cell (.rows
  .cell .cell)) (.rows (.rows (.rows .cell (.rows .cell .cell)) (.rows .cell .cell)) (.rows (.rows (.rows .cell .cell) (.rows (.rows .cell .cell)
  .gone)) (.rows .gone (.rows (.rows .cell .cell) (.rows .cell .cell))))))) (.rows (.rows (.rows (.rows (.rows (.rows .cell .cell) .cell) (.rows .cell
  .cell)) (.rows (.rows (.rows .cell .cell) .cell) .cell)) (.rows (.rows (.rows .cell (.rows .cell .cell)) .cell) (.rows .cell .cell))) (.rows (.rows
  .cell .cell) (.rows .cell .cell)))))))], [(2889622, 3156938534, 0), (2915222, 3154504162, 0), (2926486, 3152752962, 0), (2951062, 3148093969, 0),
  (2987926, 3135702118, 0), (2995087, 1058982966, 0), (2996118, 3129519193, 0), (2997142, 3128542495, 0), (3005334, 3111448683, 0), (3006358,
  3105273259, 0), (3007382, 3093427289, 0), (3008406, 941024591, 0), (3009430, 956558739, 0), (3010454, 962731944, 0), (3026838, 987267925, 0),
  (3027862, 988038398, 0), (3051414, 997797998, 0), (3063702, 1000326498, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell .cell) (.cols .cell (.rows (.rows (.rows .cell .cell) (.rows (.rows .cell .cell)
  .cell)) (.rows .cell .cell)))))], [(3208083, 1050023445, 0), (3218326, 1016450424, 0), (3257235, 1050165356, 0), (3264406, 1018577510, 0), (3279766,
  1019284669, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols (.rows (.rows .cell .cell) .cell) (.rows (.rows (.rows .cell .cell) .cell) .cell))))], [(3527574, 1026988403,
  0), (3560342, 1027725523, 0)]),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols .cell (.cols (.cols .cell (.rows .cell .cell)) (.cols .cell .cell)))], [])]

theorem run13_12Sweep : Plane.slim ⟨100, 306, 246, 134, 11, 10, 446, byParts⟩ 7 2 33 11 7 7 261151 0 13 8 8192 911 919 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (8, 1), (8, 2)] [(3, 1)] run13_12Hard run13_12Cuts 8 16 = true := by decide +kernel

theorem run13_12Table : hardAll true 77 0 run13_12Hard = true := by decide +kernel

theorem run13_12Codes : codes true 77 0 run13_12Cuts = true := by decide +kernel

def run13_13Hard : List Nat := []

def run13_13Cuts : Marks := [([(5, .cols (.cols .cell .cell) .cell), (7, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols (.cols (.cols .cell .cell) (.cols .cell .cell))
  (.cols .cell .cell))], [(2255778, 3215695787, 7), (2303895, 3189956394, 8)]),
  ([(5, .cols (.cols .cell .cell) .cell), (8, .cols .cell .cell), (9, .cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell))], []),
  ([(7, .cols (.cols (.cols .cell .cell) .cell) .cell), (8, .cols .cell .cell), (9, .cols (.cols (.cols (.rows (.rows .cell (.rows .cell .cell)) .cell)
  .cell) .cell) (.cols .cell .cell))], [(2656157, 3208430426, 8), (2693015, 3187444319, 8), (2710423, 3187233653, 8), (2760613, 3218401876, 7),
  (2849707, 3223193920, 6)]),
  ([(6, .cols .cell .cell), (7, .cols (.cols (.cols .cell .cell) .cell) .cell), (8, .cols .cell .cell), (9, .cols (.cols (.cols .cell .cell) .cell)
  (.cols (.cols .cell .cell) .cell))], [(3088279, 3182740599, 8)]),
  ([(7, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols (.cols (.cols (.rows .cell (.rows .cell .cell)) .cell) (.cols .cell .cell)) .cell)],
  [(3291062, 3230153762, 5), (3401623, 3178968474, 8), (3405720, 3189888034, 8)]),
  ([(5, .cols .cell .cell), (7, .cols .cell (.cols .cell .cell)), (8, .cols (.cols (.cols .cell (.rows .cell (.rows .cell .cell))) .cell) (.cols .cell
  .cell)), (9, .cols (.cols (.cols (.rows .cell .cell) .cell) (.cols (.rows (.rows .cell .cell) .cell) .cell)) (.cols .cell .cell))], [(3483543,
  3177109880, 8), (3494811, 3202864579, 8), (3576777, 3239129953, 1), (3580858, 3231787869, 4), (3586967, 3174781637, 8)]),
  ([(8, .cols (.cols .cell (.cols .cell .cell)) .cell), (9, .cols (.cols (.cols (.rows .cell (.rows .cell .cell)) (.rows .cell (.rows (.rows .cell
  .cell) .cell))) (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell))], [(3739545, 3194650268, 8), (3872678, 3218680548, 7), (3888077, 3240647752,
  0), (3925911, 3163686115, 8)]),
  ([(5, .cols .cell .cell), (7, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols (.cols (.cols (.rows (.rows (.rows (.rows .cell .cell) .cell)
  (.rows .cell (.rows .cell (.rows .cell (.rows .cell .cell))))) (.rows (.rows .cell (.rows .cell (.rows .cell (.rows (.rows .cell .cell) .cell))))
  (.rows (.rows (.rows (.rows .cell (.rows .cell .cell)) (.rows .cell (.rows (.rows .cell .cell) (.rows .cell .gone)))) (.rows (.rows .gone (.rows
  (.rows .gone .cell) .cell)) (.rows (.rows (.rows .cell .cell) .cell) (.rows .cell .cell)))) (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell)
  (.rows (.rows .cell .cell) .cell))))) .cell) (.cols .cell .cell)) (.cols (.cols .cell (.rows .cell .cell)) (.cols .cell .cell)))], [(4033431,
  3155533084, 8), (4132759, 3130592739, 8), (4134807, 3129187939, 8), (4136855, 3126615951, 8), (4137879, 3125211552, 8), (4141975, 3118628030, 8),
  (4145047, 3108237966, 8), (4146071, 3101463123, 8), (4147095, 3083144317, 8), (4148119, 947130624, 8), (4149143, 957524037, 8), (4150167, 963136128,
  8), (4152215, 969524427, 8), (4153239, 972329786, 8)])]

theorem run13_13Sweep : Plane.slim ⟨100, 306, 246, 134, 11, 10, 446, byParts⟩ 7 3 33 11 7 7 261151 0 13 8 8192 919 975 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (8, 1), (8, 2), (8, 3)] [(3, 5), (2, 4)] run13_13Hard run13_13Cuts 8 16 = true := by decide +kernel

theorem run13_13Table : hardAll true 77 0 run13_13Hard = true := by decide +kernel

theorem run13_13Codes : codes true 77 0 run13_13Cuts = true := by decide +kernel

def run13_14Hard : List Nat := []

def run13_14Cuts : Marks := [([], [(2105300, 3244185418, 26)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3781619, 3263869012, 12)]),
  ([(20, .cols .cell .cell)], [])]

theorem run13_14Sweep : Plane.slim ⟨100, 306, 246, 134, 11, 10, 446, byParts⟩ 7 2 33 11 7 7 261151 0 13 8 8192 975 1024 [(8, 0), (8, 1), (8, 2)] [(2,
  4), (1, 9), (0, 15)] run13_14Hard run13_14Cuts 8 16 = true := by decide +kernel

theorem run13_14Table : hardAll true 77 0 run13_14Hard = true := by decide +kernel

theorem run13_14Codes : codes true 77 0 run13_14Cuts = true := by decide +kernel

def run13_15Hard : List Nat := []

def run13_15Cuts : Marks := [([], []),
  ([], [(4677648, 1116917295, 21)]),
  ([(9, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], [(5516297, 1123452869, 27)]),
  ([], []),
  ([], [])]

theorem run13_15Sweep : Plane.slim ⟨100, 306, 246, 134, 11, 10, 446, byParts⟩ 7 3 33 11 7 7 261151 0 13 8 8192 1 111 [(8, 0), (8, 1), (8, 2), (8, 3)]
  [(0, 14), (1, 8), (2, 8), (3, 6)] run13_15Hard run13_15Cuts 16 24 = true := by decide +kernel

theorem run13_15Table : hardAll true 77 0 run13_15Hard = true := by decide +kernel

theorem run13_15Codes : codes true 77 0 run13_15Cuts = true := by decide +kernel

def run13_16Hard : List Nat := []

def run13_16Cuts : Marks := [([], []),
  ([], []),
  ([], [(4731100, 1096164037, 7)]),
  ([(11, .cols .cell .cell)], []),
  ([(12, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run13_16Sweep : Plane.slim ⟨100, 306, 246, 134, 11, 10, 446, byParts⟩ 7 5 33 11 7 7 261151 0 13 8 8192 111 415 [(8, 2), (8, 3), (8, 4), (8,
  5)] [(3, 2), (4, 8), (5, 5)] run13_16Hard run13_16Cuts 16 24 = true := by decide +kernel

theorem run13_16Table : hardAll true 77 0 run13_16Hard = true := by decide +kernel

theorem run13_16Codes : codes true 77 0 run13_16Cuts = true := by decide +kernel

def run13_17Hard : List Nat := []

def run13_17Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(5, .cols .cell .cell)], [(5593534, 1092791118, 11)]),
  ([], [(5862901, 1092246044, 9)]),
  ([], [])]

theorem run13_17Sweep : Plane.slim ⟨100, 306, 246, 134, 11, 10, 446, byParts⟩ 7 5 33 11 7 7 261151 0 13 8 8192 415 783 [(8, 4), (8, 5)] [(5, 11), (4,
  1)] run13_17Hard run13_17Cuts 16 24 = true := by decide +kernel

theorem run13_17Table : hardAll true 77 0 run13_17Hard = true := by decide +kernel

theorem run13_17Codes : codes true 77 0 run13_17Cuts = true := by decide +kernel

def run13_18Hard : List Nat := []

def run13_18Cuts : Marks := [([(1, .cols .cell (.cols .cell .cell)), (4, .cols .cell (.cols .cell .cell))], [(4342675, 1053155363, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell))), (2, .cols .cell .cell)], [(4687685, 1083374756, 6)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.rows .cell .cell))))], [(4731760, 1077163973, 3), (4920214, 1042207721, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell))), (2, .cols .cell (.cols .cell .cell))], [(5051284, 1051943769, 0), (5129069, 1077939882, 4),
  (5216149, 1049269343, 0)]),
  ([(1, .cols .cell .cell), (4, .cols (.cols .cell (.cols .cell .cell)) .cell)], [(5472146, 1057973971, 0), (5495614, 1083965415, 7)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], [(5685084, 1081377493, 5)]),
  ([(1, .cols .cell .cell), (3, .cols .cell .cell), (6, .cols .cell (.cols .cell (.cols .cell .cell)))], [(5877647, 1062769682, 0)]),
  ([(1, .cols .cell .cell), (3, .cols .cell .cell)], [])]

theorem run13_18Sweep : Plane.slim ⟨100, 306, 246, 134, 11, 10, 446, byParts⟩ 7 4 33 11 7 7 261151 0 13 8 8192 783 919 [(7, 0), (8, 0), (8, 1), (8,
  2), (8, 3), (8, 4)] [(4, 7), (3, 3)] run13_18Hard run13_18Cuts 16 24 = true := by decide +kernel

theorem run13_18Table : hardAll true 77 0 run13_18Hard = true := by decide +kernel

theorem run13_18Codes : codes true 77 0 run13_18Cuts = true := by decide +kernel

def run13_19Hard : List Nat := []

def run13_19Cuts : Marks := [([(1, .cols (.cols .cell .cell) .cell), (2, .cols (.cols (.cols (.rows (.rows (.rows (.rows (.rows (.rows (.rows .cell (.rows .cell .cell)) (.rows
  .cell .cell)) .cell) (.rows .cell .cell)) (.rows .cell .cell)) (.rows (.rows (.rows .cell .cell) .cell) .cell)) (.rows (.rows (.rows .cell .cell)
  .cell) .cell)) .cell) .cell) (.cols .cell .cell))], [(4220825, 3192038786, 1), (4298647, 1011121905, 1), (4367256, 3181586509, 1), (4443031,
  1019146708, 1)]),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols (.cols (.cols (.rows (.rows .cell (.rows .cell (.rows (.rows .cell .cell) .cell))) (.rows (.rows
  .cell .cell) .cell)) .cell) (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell))], [(4495263, 3209534317, 0)]),
  ([(1, .cols .cell .cell), (2, .cols (.cols (.cols (.rows .cell .cell) (.rows .cell .cell)) (.cols .cell .cell)) (.cols .cell (.cols .cell .cell)))],
  [(4770711, 1028047114, 1), (4822936, 3174468900, 1), (4876184, 3173389209, 1), (4931479, 1031306604, 1)]),
  ([(1, .cols .cell .cell), (2, .cols (.cols (.cols (.rows (.rows .cell .cell) .cell) (.rows (.rows (.rows (.rows .cell (.rows (.rows (.rows .cell
  (.rows .cell .cell)) .cell) .cell)) .cell) .cell) (.rows .cell .cell))) (.cols .cell .cell)) (.cols .cell (.cols .cell .cell)))], [(5012376,
  3170400760, 1), (5080988, 3202172521, 1), (5093272, 3167169767, 1), (5107617, 3212593691, 0), (5223320, 3161526886, 1)]),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols (.cols (.cols .cell (.rows (.rows (.rows .cell .cell) (.rows (.rows .cell (.rows .cell .cell))
  (.rows .cell (.rows .cell (.rows .cell (.rows (.rows .cell .cell) .cell)))))) (.rows (.rows (.rows (.rows .cell .cell) (.rows (.rows .cell (.rows
  .cell .cell)) .cell)) (.rows (.rows (.rows .cell .cell) (.rows (.rows .cell (.rows .cell .cell)) (.rows .cell .gone))) (.rows (.rows .gone (.rows
  (.rows .gone .cell) .cell)) (.rows .cell .cell)))) (.rows (.rows (.rows (.rows .cell .cell) (.rows .cell (.rows (.rows .cell .cell) .cell))) (.rows
  (.rows .cell .cell) .cell)) (.rows .cell .cell))))) (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell))], [(5259159, 1034814426, 1), (5270424,
  3157817762, 1), (5382040, 3142357052, 1), (5390232, 3139802880, 1), (5402520, 3134609543, 1), (5416856, 3122419613, 1), (5417880, 3121145415, 1),
  (5420952, 3114084607, 1), (5421976, 3110900369, 1), (5423000, 3105805470, 1), (5424024, 3097636938, 1), (5425048, 3059173733, 1), (5426072,
  949270720, 1), (5427096, 957879404, 1), (5428120, 962972415, 1), (5431192, 971469552, 1), (5437336, 979909878, 1), (5443480, 984504729, 1),
  (5448600, 987683620, 1), (5498776, 1001279776, 1)]),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols (.cols (.cols .cell (.rows (.rows (.rows (.rows .cell .cell) .cell) (.rows .cell .cell)) (.rows
  (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell) .cell) (.rows .cell .cell)))) (.cols .cell .cell)) (.cols .cell .cell))], [(5556120,
  1008380787, 1), (5752728, 1019217432, 1)]),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) .cell), (2, .cols (.cols (.cols .cell (.rows (.rows .cell (.rows (.rows .cell (.rows .cell (.rows .cell
  .cell))) .cell)) (.rows .cell .cell))) (.cols (.rows .cell .cell) .cell)) (.cols (.cols .cell .cell) .cell))], [(5819288, 1021738339, 1), (5821336,
  1021815718, 1)]),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols (.cols (.cols .cell .cell) (.cols (.rows (.rows .cell .cell) .cell) .cell)) (.cols .cell .cell))],
  [(6064025, 3176908987, 1), (6075296, 3209493378, 0), (6126489, 3175751356, 1), (6249369, 3173488514, 1)])]

theorem run13_19Sweep : Plane.slim ⟨100, 306, 246, 134, 11, 10, 446, byParts⟩ 7 2 33 11 7 7 261151 0 13 8 8192 919 935 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (8, 1), (8, 2)] [(3, 2)] run13_19Hard run13_19Cuts 16 24 = true := by decide +kernel

theorem run13_19Table : hardAll true 77 0 run13_19Hard = true := by decide +kernel

theorem run13_19Codes : codes true 77 0 run13_19Cuts = true := by decide +kernel

def run13_20Hard : List Nat := []

def run13_20Cuts : Marks := [([(31, .cols (.cols .cell .cell) .cell), (33, .cols .cell (.cols .cell .cell))], [(4220852, 3228817573, 31), (4348888, 3246413699, 23)]),
  ([(33, .cols .cell (.cols .cell .cell))], [(4505531, 3232083230, 30), (4552617, 3221413259, 32), (4572146, 3263077251, 11)]),
  ([(33, .cols .cell (.cols .cell .cell))], [(4834270, 3248772773, 22)]),
  ([(33, .cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell))], []),
  ([], [(5387182, 3224229648, 32)]),
  ([(32, .cols .cell .cell)], [(5610463, 3249223050, 21), (5740536, 3270304332, 5)]),
  ([(32, .cols .cell .cell), (33, .cols .cell (.cols .cell .cell))], [(6001606, 3237830334, 28)]),
  ([(31, .cols (.cols .cell .cell) .cell), (33, .cols .cell .cell)], [(6042580, 3243851360, 24)])]

theorem run13_20Sweep : Plane.slim ⟨100, 306, 246, 134, 11, 10, 446, byParts⟩ 7 3 33 11 7 7 261151 0 13 8 8192 935 1022 [(8, 0), (8, 1), (8, 2), (8,
  3)] [(3, 3), (2, 8), (1, 9), (0, 13)] run13_20Hard run13_20Cuts 16 24 = true := by decide +kernel

theorem run13_20Table : hardAll true 77 0 run13_20Hard = true := by decide +kernel

theorem run13_20Codes : codes true 77 0 run13_20Cuts = true := by decide +kernel

def run13_21Hard : List Nat := []

def run13_21Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run13_21Sweep : Plane.slim ⟨100, 306, 246, 134, 11, 10, 446, byParts⟩ 7 0 33 11 7 7 261151 0 13 8 8192 1022 1024 [(8, 0)] [(0, 2)]
  run13_21Hard run13_21Cuts 16 24 = true := by decide +kernel

theorem run13_21Table : hardAll true 77 0 run13_21Hard = true := by decide +kernel

theorem run13_21Codes : codes true 77 0 run13_21Cuts = true := by decide +kernel

def run13_22Hard : List Nat := []

def run13_22Cuts : Marks := [([], []),
  ([], []),
  ([], [(6884402, 1106210596, 9)]),
  ([], []),
  ([], []),
  ([], [(7645235, 1106023854, 8)]),
  ([], []),
  ([], [])]

theorem run13_22Sweep : Plane.slim ⟨100, 306, 246, 134, 11, 10, 446, byParts⟩ 7 3 33 11 7 7 261151 0 13 8 8192 1 111 [(8, 0), (8, 1), (8, 2), (8, 3)]
  [(0, 14), (1, 8), (2, 8), (3, 6)] run13_22Hard run13_22Cuts 24 32 = true := by decide +kernel

theorem run13_22Table : hardAll true 77 0 run13_22Hard = true := by decide +kernel

theorem run13_22Codes : codes true 77 0 run13_22Cuts = true := by decide +kernel

end AsIf.Digamma
