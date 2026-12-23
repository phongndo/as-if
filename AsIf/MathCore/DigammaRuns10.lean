import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run3. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run3_2Hard : List Nat := []

def run3_2Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7341453, 1144596902, 13)])]

theorem run3_2Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 9 33 10 11 5 8192 9 3 0 8 511 4607 [(0, 6), (0, 7), (0, 8), (0, 9)] [(6,
  8), (7, 8), (8, 8), (9, 1)] run3_2Hard run3_2Cuts 0 8 = true := by decide +kernel

theorem run3_2Table : hardAll true 67 0 run3_2Hard = true := by decide +kernel

theorem run3_2Codes : codes true 67 0 run3_2Cuts = true := by decide +kernel

def run3_3Hard : List Nat := [7358219]

def run3_3Cuts : Marks := [([], []),
  ([(3, .cols .cell .cell)], [(1067629, 1113909772, 2)]),
  ([(4, .cols .cell (.cols .cell .cell)), (12, .cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell)], []),
  ([(4, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([], [(5249796, 1125790362, 14), (5263686, 1112784728, 1)]),
  ([], []),
  ([], [])]

theorem run3_3Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 11 33 10 11 5 8192 9 3 0 8 4607 24575 [(0, 6), (0, 7), (0, 8), (0, 9),
  (0, 10), (0, 11)] [(9, 7), (10, 8), (11, 4)] run3_3Hard run3_3Cuts 0 8 = true := by decide +kernel

theorem run3_3Table : hardAll true 67 0 run3_3Hard = true := by decide +kernel

theorem run3_3Codes : codes true 67 0 run3_3Cuts = true := by decide +kernel

def run3_4Hard : List Nat := [2132667, 6325508]

def run3_4Cuts : Marks := [([], []),
  ([], [(1096326, 1103136669, 4)]),
  ([(8, .cols .cell .cell)], [(2134570, 1106384494, 6)]),
  ([], [(3190737, 1103941877, 5)]),
  ([(8, .cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell)))], [(4229042, 1107454812, 7), (4248584, 1101884256, 2)]),
  ([(7, .cols (.cols .cell .cell) .cell)], [(5278766, 1107145477, 7)]),
  ([], [(6337739, 1103724667, 4)]),
  ([], [(7370313, 1108679327, 9)])]

theorem run3_4Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 12 33 10 11 5 8192 9 3 0 8 24575 65535 [(0, 8), (0, 9), (0, 10), (0,
  11), (0, 12)] [(11, 4), (12, 8)] run3_4Hard run3_4Cuts 0 8 = true := by decide +kernel

theorem run3_4Table : hardAll true 67 0 run3_4Hard = true := by decide +kernel

theorem run3_4Codes : codes true 67 0 run3_4Cuts = true := by decide +kernel

def run3_5Hard : List Nat := []

def run3_5Cuts : Marks := [([], [(91061, 1096159079, 3)]),
  ([], []),
  ([(7, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell)], [(3263366, 1093658234, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([(6, .cols (.cols .cell (.cols .cell .cell)) .cell)], [])]

theorem run3_5Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 13 33 10 11 5 8192 9 3 0 8 65535 122879 [(0, 10), (0, 11), (0, 12), (0,
  13)] [(13, 7)] run3_5Hard run3_5Cuts 0 8 = true := by decide +kernel

theorem run3_5Table : hardAll true 67 0 run3_5Hard = true := by decide +kernel

theorem run3_5Codes : codes true 67 0 run3_5Cuts = true := by decide +kernel

def run3_6Hard : List Nat := []

def run3_6Cuts : Marks := [([], []),
  ([], [(1227104, 1089621135, 0)]),
  ([], []),
  ([], [(3315408, 1090618218, 1)]),
  ([(1, .cols .cell (.cols (.cols .cell .cell) .cell))], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run3_6Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 13 33 10 11 5 8192 9 3 0 8 122879 180223 [(0, 10), (0, 11), (0, 12), (0,
  13)] [(13, 7)] run3_6Hard run3_6Cuts 0 8 = true := by decide +kernel

theorem run3_6Table : hardAll true 67 0 run3_6Hard = true := by decide +kernel

theorem run3_6Codes : codes true 67 0 run3_6Cuts = true := by decide +kernel

def run3_7Hard : List Nat := []

def run3_7Cuts : Marks := [([], []),
  ([], [(1278806, 1086498196, 0)]),
  ([], []),
  ([], [(3375522, 1086911535, 0)]),
  ([], []),
  ([], [(5429674, 1089744961, 6)]),
  ([], []),
  ([], [(7572595, 1087393396, 0)])]

theorem run3_7Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 13 33 10 11 5 8192 9 3 0 8 180223 237567 [(0, 13)] [(13, 7)] run3_7Hard
  run3_7Cuts 0 8 = true := by decide +kernel

theorem run3_7Table : hardAll true 67 0 run3_7Hard = true := by decide +kernel

theorem run3_7Codes : codes true 67 0 run3_7Cuts = true := by decide +kernel

def run3_8Hard : List Nat := []

def run3_8Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7621203, 1085403126, 1)])]

theorem run3_8Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 13 33 10 11 5 8192 9 3 0 8 237567 294911 [(0, 13)] [(13, 7)] run3_8Hard
  run3_8Cuts 0 8 = true := by decide +kernel

theorem run3_8Table : hardAll true 67 0 run3_8Hard = true := by decide +kernel

theorem run3_8Codes : codes true 67 0 run3_8Cuts = true := by decide +kernel

def run3_9Hard : List Nat := []

def run3_9Cuts : Marks := [([], []),
  ([], [(1386296, 1082655079, 1)]),
  ([], [(2393564, 1084087067, 6), (2404853, 1083728743, 5)]),
  ([], []),
  ([], [(4519839, 1083554378, 3)]),
  ([], []),
  ([], []),
  ([], [])]

theorem run3_9Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 13 33 10 11 5 8192 9 3 0 8 294911 352255 [(0, 13)] [(13, 7)] run3_9Hard
  run3_9Cuts 0 8 = true := by decide +kernel

theorem run3_9Table : hardAll true 67 0 run3_9Hard = true := by decide +kernel

theorem run3_9Codes : codes true 67 0 run3_9Cuts = true := by decide +kernel

def run3_10Hard : List Nat := []

def run3_10Cuts : Marks := [([], []),
  ([], [(1447610, 1080153158, 1)]),
  ([], []),
  ([], [(3552244, 1080589994, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run3_10Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 13 33 10 11 5 8192 9 3 0 8 352255 409599 [(0, 13)] [(13, 7)]
  run3_10Hard run3_10Cuts 0 8 = true := by decide +kernel

theorem run3_10Table : hardAll true 67 0 run3_10Hard = true := by decide +kernel

theorem run3_10Codes : codes true 67 0 run3_10Cuts = true := by decide +kernel

def run3_11Hard : List Nat := []

def run3_11Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [(3596045, 1078721193, 2)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7750707, 1081621403, 6)])]

theorem run3_11Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 13 33 10 11 5 8192 9 3 0 8 409599 466943 [(0, 13)] [(13, 7)]
  run3_11Hard run3_11Cuts 0 8 = true := by decide +kernel

theorem run3_11Table : hardAll true 67 0 run3_11Hard = true := by decide +kernel

theorem run3_11Codes : codes true 67 0 run3_11Cuts = true := by decide +kernel

def run3_12Hard : List Nat := []

def run3_12Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [(3627473, 1077451370, 5), (3659151, 1076202345, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7831182, 1078287240, 4)])]

theorem run3_12Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 13 33 10 11 5 8192 9 3 0 8 466943 524287 [(0, 13)] [(13, 7)]
  run3_12Hard run3_12Cuts 0 8 = true := by decide +kernel

theorem run3_12Table : hardAll true 67 0 run3_12Hard = true := by decide +kernel

theorem run3_12Codes : codes true 67 0 run3_12Cuts = true := by decide +kernel

def run3_13Hard : List Nat := []

def run3_13Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [(3726484, 1073347914, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run3_13Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 13 33 10 11 5 8192 9 3 0 8 524287 581631 [(0, 13)] [(13, 7)]
  run3_13Hard run3_13Cuts 0 8 = true := by decide +kernel

theorem run3_13Table : hardAll true 67 0 run3_13Hard = true := by decide +kernel

theorem run3_13Codes : codes true 67 0 run3_13Cuts = true := by decide +kernel

def run3_14Hard : List Nat := []

def run3_14Cuts : Marks := [([], [(591933, 1070045040, 5)]),
  ([], []),
  ([], [(2723030, 1068877548, 1)]),
  ([], [(3745070, 1071833827, 4)]),
  ([], []),
  ([], [(5871035, 1070687115, 1)]),
  ([], []),
  ([], [])]

theorem run3_14Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 13 33 10 11 5 8192 9 3 0 8 581631 638975 [(0, 13)] [(13, 7)]
  run3_14Hard run3_14Cuts 0 8 = true := by decide +kernel

theorem run3_14Table : hardAll true 67 0 run3_14Hard = true := by decide +kernel

theorem run3_14Codes : codes true 67 0 run3_14Cuts = true := by decide +kernel

def run3_15Hard : List Nat := []

def run3_15Cuts : Marks := [([(5, .cols (.cols .cell .cell) .cell)], [(649173, 1064972282, 4)]),
  ([], []),
  ([(2, .cols .cell .cell)], [(2750003, 1066490777, 4), (2779310, 1062067856, 0)]),
  ([], []),
  ([], []),
  ([(1, .cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell)))], [(5914295, 1066755480, 2)]),
  ([], [(6952002, 1068356378, 3)]),
  ([], [(8000012, 1068945810, 3)])]

theorem run3_15Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 13 33 10 11 5 8192 9 3 0 8 638975 688127 [(0, 9), (0, 10), (0, 11), (0,
  12), (0, 13)] [(13, 6)] run3_15Hard run3_15Cuts 0 8 = true := by decide +kernel

theorem run3_15Table : hardAll true 67 0 run3_15Hard = true := by decide +kernel

theorem run3_15Codes : codes true 67 0 run3_15Cuts = true := by decide +kernel

def run3_16Hard : List Nat := []

def run3_16Cuts : Marks := [([(1, .cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell (.cols .cell .cell)))), (3, .cols .cell .cell), (4, .cols (.cols .cell .cell)
  (.cols (.cols .cell .cell) .cell))], [(712222, 1047528777, 1), (713007, 1046839797, 0), (720420, 1040228759, 0)]),
  ([(1, .cols .cell .cell), (2, .cols .cell .cell), (3, .cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell))], [(1767557, 1048455932, 0),
  (1769092, 1047069492, 0)]),
  ([(1, .cols .cell .cell), (2, .cols (.cols .cell (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell)) .cell)], [(2803529, 1057081258, 1),
  (2815293, 1052033893, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) .cell)], [(3858750, 1057073450, 0), (3864609, 1054572580, 0)]),
  ([(1, .cols .cell .cell)], [(4898072, 1060400207, 2), (4898440, 1060321824, 2)]),
  ([], []),
  ([], [(7002209, 1061263895, 1), (7010911, 1059329862, 0)]),
  ([(3, .cols .cell (.cols .cell .cell))], [(8034541, 1065567965, 3), (8042349, 1064149917, 2), (8056780, 1061008256, 0)])]

theorem run3_16Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 13 33 10 11 5 8192 9 3 0 8 688127 720895 [(0, 7), (0, 8), (0, 9), (0,
  10), (0, 11), (0, 12), (0, 13)] [(13, 4)] run3_16Hard run3_16Cuts 0 8 = true := by decide +kernel

theorem run3_16Table : hardAll true 67 0 run3_16Hard = true := by decide +kernel

theorem run3_16Codes : codes true 67 0 run3_16Cuts = true := by decide +kernel

def run3_17Hard : List Nat := []

def run3_17Cuts : Marks := [([(1, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols .cell .cell)) (.cols
  (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols .cell .cell)) (.cols (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell))
  (.cols (.cols .cell .cell) (.cols .cell .cell))))))], [(722965, 1035640046, 0), (725328, 1030796682, 0), (727032, 1024481039, 0), (728664,
  1011717149, 0), (728697, 1011222738, 0), (729015, 1006276746, 0), (729055, 1005076367, 0)]),
  ([(1, .cols (.cols .cell .cell) (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))))], [(1775430, 1041252418, 0)]),
  ([(1, .cols .cell (.cols (.cols (.cols .cell (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell))) .cell) .cell))], []),
  ([], []),
  ([], [(4919017, 1054557744, 0), (4920342, 1053944537, 0)]),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([], [(8065318, 1059065280, 0)])]

theorem run3_17Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 13 33 10 11 5 8192 9 3 0 8 720895 729087 [(0, 5), (0, 6), (0, 7), (0,
  8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13)] [(13, 1)] run3_17Hard run3_17Cuts 0 8 = true := by decide +kernel

theorem run3_17Table : hardAll true 67 0 run3_17Hard = true := by decide +kernel

theorem run3_17Codes : codes true 67 0 run3_17Cuts = true := by decide +kernel

def run3_18Hard : List Nat := []

def run3_18Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols (.cols (.cols .cell .cell) (.cols (.cols (.cols .cell
  .cell) .cell) .cell)) (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols .cell .cell))) (.cols (.cols
  .cell (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols .cell .gone))) (.cols .gone (.cols .gone (.cols .gone .cell))))) (.cols
  (.cols (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell)) (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols .cell
  (.cols .cell .cell)))))))) (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell)
  .cell)) (.cols .cell .cell)) (.cols (.cols .cell .cell) (.cols .cell (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell))))) (.cols (.cols
  .cell .cell) .cell))) (.cols (.cols (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell
  .cell)) (.cols .cell .cell)) (.cols (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell) (.cols .cell .cell)))) (.cols (.cols (.cols .cell
  .cell) (.cols (.cols .cell (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell)) (.cols (.cols .cell .cell) .cell))) (.cols (.cols .cell
  .cell) .cell))) (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)))], [(729389, 991846081, 0), (729440, 987704583, 0), (729461,
  985179324, 0), (729528, 972471322, 0), (729534, 969584320, 0), (729538, 967659610, 0), (729555, 952235771, 0), (729558, 945009575, 0), (729559,
  941159788, 0), (729560, 935095872, 0), (729561, 923656974, 0), (729562, 3065654601, 0), (729563, 3080980557, 0), (729564, 3087844020, 0), (729565,
  3091693906, 0), (729567, 3097395039, 0), (729571, 3104439960, 0), (729574, 3107327473, 0), (729577, 3110215022, 0), (729622, 3126707657, 0),
  (729709, 3137820000, 0), (729725, 3138783098, 0), (729788, 3142575937, 0), (729887, 3147133086, 0), (729905, 3147675243, 0), (729979, 3149904550,
  0), (730019, 3151109874, 0), (730024, 3151260554, 0), (730590, 3161227505, 0), (730800, 3163453075, 0)])]

theorem run3_18Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 10 33 10 11 5 8192 9 3 0 8 729087 737279 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10)] [(13, 1)] run3_18Hard run3_18Cuts 0 1 = true := by decide +kernel

theorem run3_18Table : hardAll true 67 0 run3_18Hard = true := by decide +kernel

theorem run3_18Codes : codes true 67 0 run3_18Cuts = true := by decide +kernel

end AsIf.Digamma
