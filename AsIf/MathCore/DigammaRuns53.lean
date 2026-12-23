import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run18, run19. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run18_11Hard : List Nat := [5219665, 5424977, 5441330, 5484849, 5509170, 5722865, 6117425]

def run18_11Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [(5064146, 1095053144, 5)]),
  ([(6, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run18_11Sweep : Plane.slim ⟨100, 136, 246, 134, 10, 5, 276, byParts⟩ 7 1 33 10 6 7 262113 0 18 13 262144 17 24 [(13, 0), (13, 1)] [(1, 1), (0,
  5)] run18_11Hard run18_11Cuts 16 24 = true := by decide +kernel

theorem run18_11Table : hardAll true 82 0 run18_11Hard = true := by decide +kernel

theorem run18_11Codes : codes true 82 0 run18_11Cuts = true := by decide +kernel

def run18_12Hard : List Nat := []

def run18_12Cuts : Marks := [([], [(4249119, 3247969751, 0)]),
  ([], [(4635709, 1076091267, 2)]),
  ([], [(4864477, 1076164300, 2)]),
  ([], [(5175903, 3247932646, 0)]),
  ([], [(5331006, 3224686823, 1), (5367710, 3224675618, 1), (5408829, 1076333130, 2)]),
  ([], [(5616127, 3247915901, 0), (5740351, 3247911271, 0)]),
  ([], [(5847133, 1076464299, 2)]),
  ([], [(6202718, 3224428452, 1)])]

theorem run18_12Sweep : Plane.slim ⟨100, 136, 246, 134, 10, 5, 276, byParts⟩ 7 0 33 10 6 7 262113 0 18 13 262144 24 32 [(13, 0)] [(0, 8)] run18_12Hard
  run18_12Cuts 16 24 = true := by decide +kernel

theorem run18_12Table : hardAll true 82 0 run18_12Hard = true := by decide +kernel

theorem run18_12Codes : codes true 82 0 run18_12Cuts = true := by decide +kernel

def run18_13Hard : List Nat := []

def run18_13Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [(7256231, 1099394166, 1)]),
  ([], []),
  ([], [(7615397, 1100480576, 3)]),
  ([], []),
  ([], [])]

theorem run18_13Sweep : Plane.slim ⟨100, 136, 246, 134, 10, 5, 276, byParts⟩ 7 0 33 10 6 7 262113 0 18 13 262144 1 9 [(13, 0)] [(0, 8)] run18_13Hard
  run18_13Cuts 24 32 = true := by decide +kernel

theorem run18_13Table : hardAll true 82 0 run18_13Hard = true := by decide +kernel

theorem run18_13Codes : codes true 82 0 run18_13Cuts = true := by decide +kernel

def run18_14Hard : List Nat := [6340685, 6465518, 7014478, 7253998, 7479888, 7987087, 8240399]

def run18_14Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run18_14Sweep : Plane.slim ⟨100, 136, 246, 134, 10, 5, 276, byParts⟩ 7 1 33 10 6 7 262113 0 18 13 262144 9 17 [(13, 0), (13, 1)] [(0, 4), (1,
  2)] run18_14Hard run18_14Cuts 24 32 = true := by decide +kernel

theorem run18_14Table : hardAll true 82 0 run18_14Hard = true := by decide +kernel

theorem run18_14Codes : codes true 82 0 run18_14Cuts = true := by decide +kernel

def run18_15Hard : List Nat := [6312849, 6728561, 7329586, 7746450]

def run18_15Cuts : Marks := [([], []),
  ([], [(6602388, 1094457423, 3)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7877111, 1093204020, 0)]),
  ([], [])]

theorem run18_15Sweep : Plane.slim ⟨100, 136, 246, 134, 10, 5, 276, byParts⟩ 7 1 33 10 6 7 262113 0 18 13 262144 17 24 [(13, 0), (13, 1)] [(1, 1), (0,
  5)] run18_15Hard run18_15Cuts 24 32 = true := by decide +kernel

theorem run18_15Table : hardAll true 82 0 run18_15Hard = true := by decide +kernel

theorem run18_15Codes : codes true 82 0 run18_15Cuts = true := by decide +kernel

def run18_16Hard : List Nat := []

def run18_16Cuts : Marks := [([], [(6312859, 1088757887, 4), (6354141, 1076611080, 2)]),
  ([], [(6660957, 1076697473, 2)]),
  ([], [(6878622, 3224238528, 1)]),
  ([], []),
  ([], [(7396925, 1076897730, 2), (7523999, 3247848942, 0)]),
  ([], [(7801885, 1077003972, 2)]),
  ([], [(8064702, 3223924719, 1), (8115006, 3223911915, 1)]),
  ([], [(8252958, 3223877000, 1), (8363355, 1089031708, 4)])]

theorem run18_16Sweep : Plane.slim ⟨100, 136, 246, 134, 10, 5, 276, byParts⟩ 7 0 33 10 6 7 262113 0 18 13 262144 24 32 [(13, 0)] [(0, 8)] run18_16Hard
  run18_16Cuts 24 32 = true := by decide +kernel

theorem run18_16Table : hardAll true 82 0 run18_16Hard = true := by decide +kernel

theorem run18_16Codes : codes true 82 0 run18_16Cuts = true := by decide +kernel

def run19_0Hard : List Nat := []

def run19_0Cuts : Marks := [([], [(14641, 1105705249, 14)]),
  ([], [(88295, 1096606201, 8), (124271, 3223781271, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(338655, 3223676952, 0), (349167, 3223671902, 0)]),
  ([], [(424367, 3223635960, 0)]),
  ([], [(461647, 3223618254, 0)])]

theorem run19_0Sweep : Plane.slim ⟨100, 105, 190, 106, 6, 4, 245, byParts⟩ 6 0 33 6 6 6 65520 0 19 12 524288 1 16 [(12, 0)] [(0, 15)] run19_0Hard
  run19_0Cuts 0 8 = true := by decide +kernel

theorem run19_0Table : hardAll true 83 0 run19_0Hard = true := by decide +kernel

theorem run19_0Codes : codes true 83 0 run19_0Cuts = true := by decide +kernel

def run19_1Hard : List Nat := []

def run19_1Cuts : Marks := [([], [(574079, 3223565307, 0)]),
  ([], []),
  ([], [(711087, 3223501675, 0), (717513, 1095370768, 6)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1005563, 1093857566, 4)])]

theorem run19_1Sweep : Plane.slim ⟨100, 105, 190, 106, 6, 4, 245, byParts⟩ 6 0 33 6 6 6 65520 0 19 12 524288 1 16 [(12, 0)] [(0, 15)] run19_1Hard
  run19_1Cuts 8 16 = true := by decide +kernel

theorem run19_1Table : hardAll true 83 0 run19_1Hard = true := by decide +kernel

theorem run19_1Codes : codes true 83 0 run19_1Cuts = true := by decide +kernel

def run19_2Hard : List Nat := []

def run19_2Cuts : Marks := [([], []),
  ([], [(1134111, 3223311088, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1417023, 3223188295, 0)]),
  ([], []),
  ([], [(1523326, 1085805034, 1)])]

theorem run19_2Sweep : Plane.slim ⟨100, 105, 190, 106, 6, 4, 245, byParts⟩ 6 0 33 6 6 6 65520 0 19 12 524288 1 16 [(12, 0)] [(0, 15)] run19_2Hard
  run19_2Cuts 16 24 = true := by decide +kernel

theorem run19_2Table : hardAll true 83 0 run19_2Hard = true := by decide +kernel

theorem run19_2Codes : codes true 83 0 run19_2Cuts = true := by decide +kernel

def run19_3Hard : List Nat := []

def run19_3Cuts : Marks := [([], []),
  ([], [(1639057, 1105797906, 14)]),
  ([], [(1729631, 3223056665, 0)]),
  ([], [(1809416, 1096144773, 7)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(2041193, 1095513080, 6), (2075199, 3222915809, 0)])]

theorem run19_3Sweep : Plane.slim ⟨100, 105, 190, 106, 6, 4, 245, byParts⟩ 6 0 33 6 6 6 65520 0 19 12 524288 1 16 [(12, 0)] [(0, 15)] run19_3Hard
  run19_3Cuts 24 32 = true := by decide +kernel

theorem run19_3Table : hardAll true 83 0 run19_3Hard = true := by decide +kernel

theorem run19_3Codes : codes true 83 0 run19_3Cuts = true := by decide +kernel

def run19_4Hard : List Nat := []

def run19_4Cuts : Marks := [([], []),
  ([], []),
  ([], [(2237335, 1096843131, 8)]),
  ([], []),
  ([], [(2384015, 3222793815, 0), (2422117, 1098407065, 10)]),
  ([], []),
  ([], [(2496526, 1086001449, 1)]),
  ([], [(2594126, 1086020170, 1), (2602723, 1100030544, 12), (2617183, 3222704001, 0)])]

theorem run19_4Sweep : Plane.slim ⟨100, 105, 190, 106, 6, 4, 245, byParts⟩ 6 0 33 6 6 6 65520 0 19 12 524288 1 16 [(12, 0)] [(0, 15)] run19_4Hard
  run19_4Cuts 32 40 = true := by decide +kernel

theorem run19_4Table : hardAll true 83 0 run19_4Hard = true := by decide +kernel

theorem run19_4Codes : codes true 83 0 run19_4Cuts = true := by decide +kernel

def run19_5Hard : List Nat := []

def run19_5Cuts : Marks := [([], []),
  ([], []),
  ([], [(2796399, 3222636252, 0)]),
  ([], [(2837839, 3222620740, 0)]),
  ([], [(2900130, 1101555933, 13), (2917982, 1086081116, 1), (2933691, 1094053319, 4), (2941311, 3222582259, 0)]),
  ([], []),
  ([], []),
  ([], [(3114893, 1091340965, 2), (3123301, 1098472961, 10), (3143663, 3222508010, 0)])]

theorem run19_5Sweep : Plane.slim ⟨100, 105, 190, 106, 6, 4, 245, byParts⟩ 6 0 33 6 6 6 65520 0 19 12 524288 1 16 [(12, 0)] [(0, 15)] run19_5Hard
  run19_5Cuts 40 48 = true := by decide +kernel

theorem run19_5Table : hardAll true 83 0 run19_5Hard = true := by decide +kernel

theorem run19_5Codes : codes true 83 0 run19_5Cuts = true := by decide +kernel

def run19_6Hard : List Nat := []

def run19_6Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [(3382213, 1098496282, 10)]),
  ([], [(3440744, 1096300370, 7)]),
  ([], []),
  ([], [(3563730, 1101585881, 13), (3594546, 1101587232, 13)]),
  ([], [])]

theorem run19_6Sweep : Plane.slim ⟨100, 105, 190, 106, 6, 4, 245, byParts⟩ 6 0 33 6 6 6 65520 0 19 12 524288 1 16 [(12, 0)] [(0, 15)] run19_6Hard
  run19_6Cuts 48 56 = true := by decide +kernel

theorem run19_6Table : hardAll true 83 0 run19_6Hard = true := by decide +kernel

theorem run19_6Codes : codes true 83 0 run19_6Cuts = true := by decide +kernel

def run19_7Hard : List Nat := []

def run19_7Cuts : Marks := [([], [(3685131, 1094120699, 4)]),
  ([], []),
  ([], [(3818639, 3222269436, 0), (3828630, 1097698703, 9)]),
  ([], [(3902959, 3222240564, 0), (3920367, 3222234628, 0)]),
  ([], []),
  ([], []),
  ([], [(4067747, 1100096145, 12)]),
  ([], [])]

theorem run19_7Sweep : Plane.slim ⟨100, 105, 190, 106, 6, 4, 245, byParts⟩ 6 0 33 6 6 6 65520 0 19 12 524288 1 16 [(12, 0)] [(0, 15)] run19_7Hard
  run19_7Cuts 56 64 = true := by decide +kernel

theorem run19_7Table : hardAll true 83 0 run19_7Hard = true := by decide +kernel

theorem run19_7Codes : codes true 83 0 run19_7Cuts = true := by decide +kernel

def run19_8Hard : List Nat := []

def run19_8Cuts : Marks := [([], []),
  ([], [(4276399, 3222115032, 0), (4301542, 1097738526, 9), (4322029, 1091445599, 2)]),
  ([], [(4345678, 1086330492, 1)]),
  ([], [(4395517, 1091451644, 2)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run19_8Sweep : Plane.slim ⟨100, 105, 190, 106, 6, 4, 245, byParts⟩ 6 0 33 6 6 6 65520 0 19 12 524288 1 16 [(12, 0)] [(0, 15)] run19_8Hard
  run19_8Cuts 64 72 = true := by decide +kernel

theorem run19_8Table : hardAll true 83 0 run19_8Hard = true := by decide +kernel

theorem run19_8Codes : codes true 83 0 run19_8Cuts = true := by decide +kernel

def run19_9Hard : List Nat := []

def run19_9Cuts : Marks := [([], [(4774079, 3221953369, 0), (4774201, 1095757113, 6)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(5003007, 3221881049, 0)]),
  ([], []),
  ([], []),
  ([], [])]

theorem run19_9Sweep : Plane.slim ⟨100, 105, 190, 106, 6, 4, 245, byParts⟩ 6 0 33 6 6 6 65520 0 19 12 524288 1 16 [(12, 0)] [(0, 15)] run19_9Hard
  run19_9Cuts 72 80 = true := by decide +kernel

theorem run19_9Table : hardAll true 83 0 run19_9Hard = true := by decide +kernel

theorem run19_9Codes : codes true 83 0 run19_9Cuts = true := by decide +kernel

def run19_10Hard : List Nat := []

def run19_10Cuts : Marks := [([], [(5273533, 1091521296, 2), (5282871, 1097107385, 8)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(5557663, 3221710829, 0)]),
  ([], []),
  ([], []),
  ([], [])]

theorem run19_10Sweep : Plane.slim ⟨100, 105, 190, 106, 6, 4, 245, byParts⟩ 6 0 33 6 6 6 65520 0 19 12 524288 1 16 [(12, 0)] [(0, 15)] run19_10Hard
  run19_10Cuts 80 88 = true := by decide +kernel

theorem run19_10Table : hardAll true 83 0 run19_10Hard = true := by decide +kernel

theorem run19_10Codes : codes true 83 0 run19_10Cuts = true := by decide +kernel

def run19_11Hard : List Nat := []

def run19_11Cuts : Marks := [([], [(5815999, 3221633847, 0)]),
  ([], [(5863395, 1100166750, 12)]),
  ([], []),
  ([], []),
  ([], [(6031855, 3221570588, 0)]),
  ([], []),
  ([], [(6221503, 3221515788, 0)]),
  ([], [(6285348, 1099364087, 11)])]

theorem run19_11Sweep : Plane.slim ⟨100, 105, 190, 106, 6, 4, 245, byParts⟩ 6 0 33 6 6 6 65520 0 19 12 524288 1 16 [(12, 0)] [(0, 15)] run19_11Hard
  run19_11Cuts 88 96 = true := by decide +kernel

theorem run19_11Table : hardAll true 83 0 run19_11Hard = true := by decide +kernel

theorem run19_11Codes : codes true 83 0 run19_11Cuts = true := by decide +kernel

end AsIf.Digamma
