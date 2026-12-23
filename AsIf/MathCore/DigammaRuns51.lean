import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run17. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run17_1Hard : List Nat := []

def run17_1Cuts : Marks := [([], []),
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
  ([], [(1687190, 1096439282, 3)]),
  ([], []),
  ([], []),
  ([], [])]

theorem run17_1Sweep : Plane.slim ⟨100, 170, 200, 111, 10, 6, 310, byParts⟩ 6 1 33 10 5 6 131009 0 17 11 131072 13 29 [(11, 0), (11, 1)] [(0, 2), (1,
  7)] run17_1Hard run17_1Cuts 0 16 = true := by decide +kernel

theorem run17_1Table : hardAll true 81 0 run17_1Hard = true := by decide +kernel

theorem run17_1Codes : codes true 81 0 run17_1Cuts = true := by decide +kernel

def run17_2Hard : List Nat := []

def run17_2Cuts : Marks := [([], []),
  ([], [(253738, 1092756794, 1)]),
  ([], [(286887, 1093342911, 2)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(790880, 1094580807, 6)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(2073565, 1095206603, 7)])]

theorem run17_2Sweep : Plane.slim ⟨100, 170, 200, 111, 10, 6, 310, byParts⟩ 6 1 33 10 5 6 131009 0 17 11 131072 29 45 [(11, 1)] [(1, 8)] run17_2Hard
  run17_2Cuts 0 16 = true := by decide +kernel

theorem run17_2Table : hardAll true 81 0 run17_2Hard = true := by decide +kernel

theorem run17_2Codes : codes true 81 0 run17_2Cuts = true := by decide +kernel

def run17_3Hard : List Nat := [1127471, 1221165]

def run17_3Cuts : Marks := [([], []),
  ([], [(167033, 1078032844, 0)]),
  ([], []),
  ([], []),
  ([], [(539704, 1082678591, 1)]),
  ([], [(714233, 1078292871, 0)]),
  ([], [(863799, 1084729171, 2)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(2085869, 1092276042, 10)])]

theorem run17_3Sweep : Plane.slim ⟨100, 170, 200, 111, 10, 6, 310, byParts⟩ 6 1 33 10 5 6 131009 0 17 11 131072 45 58 [(11, 0), (11, 1)] [(1, 2), (0,
  9)] run17_3Hard run17_3Cuts 0 16 = true := by decide +kernel

theorem run17_3Table : hardAll true 81 0 run17_3Hard = true := by decide +kernel

theorem run17_3Codes : codes true 81 0 run17_3Cuts = true := by decide +kernel

def run17_4Hard : List Nat := [363451]

def run17_4Cuts : Marks := [([], [(51579, 3208681234, 4), (126015, 3260062150, 0)]),
  ([], [(176635, 3208434476, 4), (181183, 3260060458, 0)]),
  ([], [(303676, 3229508324, 3)]),
  ([], [(473723, 3207862420, 4)]),
  ([], [(580413, 3239395710, 2), (640699, 3207549260, 4), (649146, 1069560931, 5)]),
  ([], []),
  ([], [(905469, 3239358380, 2)]),
  ([], []),
  ([], [(1048763, 3206807680, 4), (1092219, 3206730604, 4)]),
  ([], [(1200699, 3206539728, 4)]),
  ([], [(1324538, 1070165492, 5), (1354682, 1070191484, 5), (1373694, 3248468507, 1)]),
  ([], [(1539003, 3205958043, 4), (1540860, 3228950185, 3)]),
  ([], [(1697275, 3205692681, 4)]),
  ([], [(1764282, 1070536923, 5)]),
  ([], []),
  ([], [])]

theorem run17_4Sweep : Plane.slim ⟨100, 170, 200, 111, 10, 6, 310, byParts⟩ 6 0 33 10 5 6 131009 0 17 11 131072 58 64 [(11, 0)] [(0, 6)] run17_4Hard
  run17_4Cuts 0 16 = true := by decide +kernel

theorem run17_4Table : hardAll true 81 0 run17_4Hard = true := by decide +kernel

theorem run17_4Codes : codes true 81 0 run17_4Cuts = true := by decide +kernel

def run17_5Hard : List Nat := []

def run17_5Cuts : Marks := [([], []),
  ([], [(2328449, 1117254720, 11)]),
  ([], []),
  ([], [(2573058, 1110428394, 10)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3309442, 1110445439, 10)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run17_5Sweep : Plane.slim ⟨100, 170, 200, 111, 10, 6, 310, byParts⟩ 6 0 33 10 5 6 131009 0 17 11 131072 1 13 [(11, 0)] [(0, 12)] run17_5Hard
  run17_5Cuts 16 32 = true := by decide +kernel

theorem run17_5Table : hardAll true 81 0 run17_5Hard = true := by decide +kernel

theorem run17_5Codes : codes true 81 0 run17_5Cuts = true := by decide +kernel

def run17_6Hard : List Nat := [2116367, 4072209]

def run17_6Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3296465, 1097819558, 5), (3307099, 1095659978, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(7, .cols .cell .cell)], []),
  ([], [(4084241, 1097887969, 5)])]

theorem run17_6Sweep : Plane.slim ⟨100, 170, 200, 111, 10, 6, 310, byParts⟩ 6 1 33 10 5 6 131009 0 17 11 131072 13 29 [(11, 0), (11, 1)] [(0, 2), (1,
  7)] run17_6Hard run17_6Cuts 16 32 = true := by decide +kernel

theorem run17_6Table : hardAll true 81 0 run17_6Hard = true := by decide +kernel

theorem run17_6Codes : codes true 81 0 run17_6Cuts = true := by decide +kernel

def run17_7Hard : List Nat := [2645164, 3214949]

def run17_7Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(2698090, 1093017965, 1)]),
  ([], []),
  ([], [(2921963, 1092825246, 0)]),
  ([], []),
  ([], []),
  ([], [(3396193, 1094680947, 5)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(4130668, 1092705064, 0)])]

theorem run17_7Sweep : Plane.slim ⟨100, 170, 200, 111, 10, 6, 310, byParts⟩ 6 1 33 10 5 6 131009 0 17 11 131072 29 45 [(11, 1)] [(1, 8)] run17_7Hard
  run17_7Cuts 16 32 = true := by decide +kernel

theorem run17_7Table : hardAll true 81 0 run17_7Hard = true := by decide +kernel

theorem run17_7Codes : codes true 81 0 run17_7Cuts = true := by decide +kernel

def run17_8Hard : List Nat := [3929776]

def run17_8Cuts : Marks := [([], []),
  ([], [(2312630, 1086638226, 3)]),
  ([], [(2477369, 1079035470, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3373240, 1083256635, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3931254, 1086933615, 3)]),
  ([], []),
  ([], [])]

theorem run17_8Sweep : Plane.slim ⟨100, 170, 200, 111, 10, 6, 310, byParts⟩ 6 1 33 10 5 6 131009 0 17 11 131072 45 58 [(11, 0), (11, 1)] [(1, 2), (0,
  9)] run17_8Hard run17_8Cuts 16 32 = true := by decide +kernel

theorem run17_8Table : hardAll true 81 0 run17_8Hard = true := by decide +kernel

theorem run17_8Codes : codes true 81 0 run17_8Cuts = true := by decide +kernel

def run17_9Hard : List Nat := []

def run17_9Cuts : Marks := [([], []),
  ([], [(2316859, 3204692463, 4)]),
  ([], []),
  ([], []),
  ([], [(2671931, 3203841821, 4)]),
  ([], []),
  ([], [(2891325, 3239155326, 2)]),
  ([], []),
  ([], []),
  ([], [(3287994, 1071709886, 5), (3324475, 3201918395, 4)]),
  ([], [(3435643, 3201601436, 4), (3508155, 3201396293, 4)]),
  ([], [(3567547, 3201229196, 4), (3655739, 3200982598, 4)]),
  ([], [(3718587, 3200807966, 4), (3746875, 3200729658, 4)]),
  ([], [(3903231, 3259965904, 0)]),
  ([], [(4029244, 3228012223, 3), (4046651, 3199910857, 4)]),
  ([(5, .rows .cell .cell)], [(4111867, 3199735342, 4), (4139195, 3199662067, 4), (4192379, 3199519921, 4)])]

theorem run17_9Sweep : Plane.slim ⟨100, 170, 200, 111, 10, 6, 310, byParts⟩ 6 0 33 10 5 6 131009 0 17 11 131072 58 64 [(10, 0), (11, 0)] [(0, 6)]
  run17_9Hard run17_9Cuts 16 32 = true := by decide +kernel

theorem run17_9Table : hardAll true 81 0 run17_9Hard = true := by decide +kernel

theorem run17_9Codes : codes true 81 0 run17_9Cuts = true := by decide +kernel

def run17_10Hard : List Nat := []

def run17_10Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(5267265, 1117286484, 11)]),
  ([], []),
  ([], []),
  ([], [(5653059, 1107683589, 9)]),
  ([], []),
  ([], [(5917321, 1100459354, 3)]),
  ([], []),
  ([], [])]

theorem run17_10Sweep : Plane.slim ⟨100, 170, 200, 111, 10, 6, 310, byParts⟩ 6 0 33 10 5 6 131009 0 17 11 131072 1 13 [(11, 0)] [(0, 12)] run17_10Hard
  run17_10Cuts 32 48 = true := by decide +kernel

theorem run17_10Table : hardAll true 81 0 run17_10Hard = true := by decide +kernel

theorem run17_10Codes : codes true 81 0 run17_10Cuts = true := by decide +kernel

def run17_11Hard : List Nat := [4996560]

def run17_11Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [(4675159, 1096508857, 2)]),
  ([(7, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(7, .cols .cell .cell)], [(5447758, 1098966354, 7)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(7, .cols .cell .cell)], []),
  ([], [])]

theorem run17_11Sweep : Plane.slim ⟨100, 170, 200, 111, 10, 6, 310, byParts⟩ 6 1 33 10 5 6 131009 0 17 11 131072 13 29 [(11, 0), (11, 1)] [(0, 2), (1,
  7)] run17_11Hard run17_11Cuts 32 48 = true := by decide +kernel

theorem run17_11Table : hardAll true 81 0 run17_11Hard = true := by decide +kernel

theorem run17_11Codes : codes true 81 0 run17_11Cuts = true := by decide +kernel

def run17_12Hard : List Nat := []

def run17_12Cuts : Marks := [([], [(4267039, 1095079371, 6)]),
  ([], []),
  ([], []),
  ([], [(4600297, 1093386752, 1)]),
  ([], [(4771101, 1095447139, 7)]),
  ([], []),
  ([], []),
  ([], [(5123499, 1093011734, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(5948068, 1094393056, 4)]),
  ([], []),
  ([], [])]

theorem run17_12Sweep : Plane.slim ⟨100, 170, 200, 111, 10, 6, 310, byParts⟩ 6 1 33 10 5 6 131009 0 17 11 131072 29 45 [(11, 1)] [(1, 8)] run17_12Hard
  run17_12Cuts 32 48 = true := by decide +kernel

theorem run17_12Table : hardAll true 81 0 run17_12Hard = true := by decide +kernel

theorem run17_12Codes : codes true 81 0 run17_12Cuts = true := by decide +kernel

def run17_13Hard : List Nat := [4386096, 5828909, 6119598]

def run17_13Cuts : Marks := [([], [(4296377, 1079684674, 0)]),
  ([], [(4378804, 1089474239, 5)]),
  ([], [(4563833, 1079772189, 0)]),
  ([], [(4646062, 1092245000, 10)]),
  ([], []),
  ([], [(4966132, 1089568560, 5)]),
  ([], [(5000183, 1085504137, 2)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(5656569, 1080111905, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run17_13Sweep : Plane.slim ⟨100, 170, 200, 111, 10, 6, 310, byParts⟩ 6 1 33 10 5 6 131009 0 17 11 131072 45 58 [(11, 0), (11, 1)] [(1, 2), (0,
  9)] run17_13Hard run17_13Cuts 32 48 = true := by decide +kernel

theorem run17_13Table : hardAll true 81 0 run17_13Hard = true := by decide +kernel

theorem run17_13Codes : codes true 81 0 run17_13Cuts = true := by decide +kernel

def run17_14Hard : List Nat := []

def run17_14Cuts : Marks := [([], [(4217147, 3199453929, 4)]),
  ([], [(4432059, 3198886691, 4)]),
  ([], [(4486782, 3248323391, 1)]),
  ([], []),
  ([], [(4792123, 3197957320, 4)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(5244027, 3196826183, 4), (5278203, 3196742170, 4), (5284092, 3227608455, 3)]),
  ([], [(5401595, 3196440582, 4)]),
  ([(5, .rows (.rows .cell .cell) .cell)], []),
  ([(5, .rows .cell .cell)], [(5644539, 3195649544, 4), (5690875, 3195428323, 4), (5766395, 3195069325, 4)]),
  ([], [(5778683, 3195011093, 4), (5855163, 3194649792, 4), (5860794, 1073380289, 5)]),
  ([], []),
  ([], [(6032442, 1073480734, 5), (6040829, 3238897120, 2), (6087483, 3193564059, 4), (6091195, 3193546853, 4)]),
  ([], [(6184571, 3193115478, 4), (6213563, 3192982105, 4)])]

theorem run17_14Sweep : Plane.slim ⟨100, 170, 200, 111, 10, 6, 310, byParts⟩ 6 0 33 10 5 6 131009 0 17 11 131072 58 64 [(9, 0), (10, 0), (11, 0)] [(0,
  6)] run17_14Hard run17_14Cuts 32 48 = true := by decide +kernel

theorem run17_14Table : hardAll true 81 0 run17_14Hard = true := by decide +kernel

theorem run17_14Codes : codes true 81 0 run17_14Cuts = true := by decide +kernel

def run17_15Hard : List Nat := []

def run17_15Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [(6741953, 1117299924, 11)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7655489, 1117307608, 11)]),
  ([], [(7738052, 1105320192, 8), (7791874, 1110530474, 10)]),
  ([], []),
  ([], []),
  ([], [(8237763, 1107727881, 9)]),
  ([], [])]

theorem run17_15Sweep : Plane.slim ⟨100, 170, 200, 111, 10, 6, 310, byParts⟩ 6 0 33 10 5 6 131009 0 17 11 131072 1 13 [(11, 0)] [(0, 12)] run17_15Hard
  run17_15Cuts 48 64 = true := by decide +kernel

theorem run17_15Table : hardAll true 81 0 run17_15Hard = true := by decide +kernel

theorem run17_15Codes : codes true 81 0 run17_15Cuts = true := by decide +kernel

end AsIf.Digamma
