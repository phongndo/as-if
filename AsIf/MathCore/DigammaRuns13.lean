import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run4. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run4_7Hard : List Nat := []

def run4_7Cuts : Marks := [([], []),
  ([], []),
  ([], [(1204473, 1084765587, 4)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(5406863, 1085033288, 2), (5414915, 1084589196, 0)]),
  ([], [(5942829, 1084474358, 0)]),
  ([], []),
  ([], [(6971809, 1085721377, 4)]),
  ([], []),
  ([], [])]

theorem run4_7Sweep : Plane.slim ⟨100, 612, 246, 134, 10, 19, 752, byParts⟩ 4 12 33 10 9 4 4096 0 4 0 16 135167 176127 [(0, 12)] [(12, 10)] run4_7Hard
  run4_7Cuts 0 16 = true := by decide +kernel

theorem run4_7Table : hardAll true 68 0 run4_7Hard = true := by decide +kernel

theorem run4_7Codes : codes true 68 0 run4_7Cuts = true := by decide +kernel

def run4_8Hard : List Nat := []

def run4_8Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(2307869, 1082214091, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(4902081, 1083920085, 8)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run4_8Sweep : Plane.slim ⟨100, 612, 246, 134, 10, 19, 752, byParts⟩ 4 12 33 10 9 4 4096 0 4 0 16 176127 217087 [(0, 12)] [(12, 10)] run4_8Hard
  run4_8Cuts 0 16 = true := by decide +kernel

theorem run4_8Table : hardAll true 68 0 run4_8Hard = true := by decide +kernel

theorem run4_8Codes : codes true 68 0 run4_8Cuts = true := by decide +kernel

def run4_9Hard : List Nat := []

def run4_9Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(2855979, 1080508002, 5)]),
  ([], []),
  ([], [(3900474, 1081204999, 6)]),
  ([], []),
  ([], [(4965526, 1080218509, 2), (4973186, 1079613129, 0)]),
  ([], []),
  ([], [(6022173, 1079891694, 0)]),
  ([], [(6522694, 1081936878, 6)]),
  ([], []),
  ([], []),
  ([], [])]

theorem run4_9Sweep : Plane.slim ⟨100, 612, 246, 134, 10, 19, 752, byParts⟩ 4 12 33 10 9 4 4096 0 4 0 16 217087 258047 [(0, 12)] [(12, 10)] run4_9Hard
  run4_9Cuts 0 16 = true := by decide +kernel

theorem run4_9Table : hardAll true 68 0 run4_9Hard = true := by decide +kernel

theorem run4_9Codes : codes true 68 0 run4_9Cuts = true := by decide +kernel

def run4_10Hard : List Nat := []

def run4_10Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [(1841974, 1077371116, 7), (1852194, 1076563763, 4)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(5512074, 1078622309, 7)]),
  ([], [(6045827, 1078026187, 4)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run4_10Sweep : Plane.slim ⟨100, 612, 246, 134, 10, 19, 752, byParts⟩ 4 12 33 10 9 4 4096 0 4 0 16 258047 299007 [(0, 12)] [(12, 10)]
  run4_10Hard run4_10Cuts 0 16 = true := by decide +kernel

theorem run4_10Table : hardAll true 68 0 run4_10Hard = true := by decide +kernel

theorem run4_10Codes : codes true 68 0 run4_10Cuts = true := by decide +kernel

def run4_11Hard : List Nat := []

def run4_11Cuts : Marks := [([], []),
  ([], [(861959, 1068464982, 0)]),
  ([], [(1361292, 1073468005, 6), (1376530, 1070753804, 2)]),
  ([], []),
  ([], []),
  ([], [(2950725, 1071729405, 2)]),
  ([], []),
  ([(5, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(6614917, 1074422069, 4)]),
  ([], []),
  ([], [(7673467, 1073776642, 1)]),
  ([], [])]

theorem run4_11Sweep : Plane.slim ⟨100, 612, 246, 134, 10, 19, 752, byParts⟩ 4 12 33 10 9 4 4096 0 4 0 16 299007 339967 [(0, 11), (0, 12)] [(12, 10)]
  run4_11Hard run4_11Cuts 0 16 = true := by decide +kernel

theorem run4_11Table : hardAll true 68 0 run4_11Hard = true := by decide +kernel

theorem run4_11Codes : codes true 68 0 run4_11Cuts = true := by decide +kernel

def run4_12Hard : List Nat := []

def run4_12Cuts : Marks := [([(6, .cols (.cols .cell .cell) .cell)], [(351517, 1065004135, 6)]),
  ([(5, .cols .cell .cell), (6, .cols .cell (.cols .cell .cell))], [(880809, 1063786175, 4), (883204, 1062719476, 4)]),
  ([], [(1400993, 1065910669, 5), (1407508, 1063610200, 4), (1416450, 1059437933, 2), (1418610, 1058381110, 1), (1424983, 1053309846, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([(3, .cols .cell .cell)], []),
  ([], [(4034793, 1064801599, 2)]),
  ([], [(4548334, 1067846680, 5), (4549589, 1067573330, 5)]),
  ([(2, .cols .cell .cell)], [(5074586, 1067744437, 5), (5085499, 1065118876, 2)]),
  ([(3, .cols .cell (.cols .cell .cell))], [(5594721, 1068958762, 6), (5597970, 1068257112, 5)]),
  ([], []),
  ([(1, .cols .cell .cell)], [(6652069, 1067619476, 3), (6659945, 1065762194, 2), (6667316, 1062451321, 0)]),
  ([(2, .cols .cell (.cols (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)) .cell))], [(7161981, 1071010446, 7), (7173586, 1068527436,
  4)]),
  ([(2, .cols .cell (.cols .cell .cell))], []),
  ([], [(8210776, 1071503978, 7)])]

theorem run4_12Sweep : Plane.slim ⟨100, 612, 246, 134, 10, 19, 752, byParts⟩ 4 12 33 10 9 4 4096 0 4 0 16 339967 376831 [(0, 6), (0, 7), (0, 8), (0,
  9), (0, 10), (0, 11), (0, 12)] [(12, 9)] run4_12Hard run4_12Cuts 0 16 = true := by decide +kernel

theorem run4_12Table : hardAll true 68 0 run4_12Hard = true := by decide +kernel

theorem run4_12Codes : codes true 68 0 run4_12Cuts = true := by decide +kernel

def run4_13Hard : List Nat := []

def run4_13Cuts : Marks := [([(1, .cols .cell (.cols (.cols (.cols (.cols .cell (.cols .cell (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell))) (.cols (.cols .cell
  .cell) .cell)) .cell) (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols
  .cell .cell)) (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) (.cols (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols
  .cell .cell)) .cell)) (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) .gone)) (.cols (.cols .gone (.cols .cell .cell))
  (.cols .cell (.cols .cell .cell)))))))))))), (2, .cols .cell (.cols .cell .cell))], [(384681, 1010456812, 0), (385002, 970881966, 0), (385010,
  958288123, 0), (385011, 955578231, 0), (385013, 944456641, 0), (385014, 930068035, 0), (385015, 3081163275, 0), (385016, 3093479426, 0), (385017,
  3099134898, 0), (385018, 3103808460, 0), (385019, 3106157015, 0)]),
  ([(1, .cols (.cols .cell .cell) (.cols .cell (.cols .cell (.cols .cell .cell))))], [(905016, 1045192883, 1), (905559, 1043999402, 0), (906397,
  1042144216, 0)]),
  ([(2, .cols .cell (.cols .cell .cell))], [(1432937, 1040658779, 0)]),
  ([(1, .cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell))], [(1951121, 1053052086, 1)]),
  ([], []),
  ([(1, .cols .cell .cell), (2, .cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell))], [(3001666, 1054089685, 1)]),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols .cell .cell), (2, .cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell)))], [(4053627, 1053221284, 0)]),
  ([], []),
  ([], []),
  ([], [(5625439, 1057642423, 0)]),
  ([(1, .cols .cell .cell)], [(6149623, 1058305570, 0)]),
  ([], []),
  ([], []),
  ([], [(7719340, 1061729410, 1), (7719808, 1061475738, 1)]),
  ([], [])]

theorem run4_13Sweep : Plane.slim ⟨100, 612, 246, 134, 10, 19, 752, byParts⟩ 4 12 33 10 9 4 4096 0 4 0 16 376831 385023 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12)] [(12, 2)] run4_13Hard run4_13Cuts 0 16 = true := by decide +kernel

theorem run4_13Table : hardAll true 68 0 run4_13Hard = true := by decide +kernel

theorem run4_13Codes : codes true 68 0 run4_13Cuts = true := by decide +kernel

def run4_14Hard : List Nat := []

def run4_14Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) .cell) (.cols (.cols .cell (.cols
  (.cols .cell .cell) .cell)) .cell)) (.cols .cell (.cols (.cols .cell .cell) .cell))) (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols .cell
  (.cols .cell .cell))) .cell))) (.cols (.cols .cell .cell) (.cols .cell (.cols (.cols .cell .cell) .cell)))) (.cols (.cols .cell .cell) .cell))
  (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell))) (.cols .cell (.cols .cell (.cols
  (.cols (.cols .cell .cell) .cell) .cell))))], [(385023, 3113862532, 0), (385036, 3124846075, 0), (385042, 3128369696, 0), (385056, 3132771580, 0),
  (385079, 3138433339, 0), (385204, 3151267030, 0), (388479, 3187093321, 0)]),
  ([(1, .cols (.cols .cell (.cols (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell)) (.cols (.cols (.cols (.cols .cell (.cols .cell (.cols
  .cell (.cols .cell (.cols .cell .cell))))) (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell .cell))) (.cols (.cols
  .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols (.cols .cell .gone) .gone) (.cols (.cols .gone .cell) (.cols .cell .cell))))) (.cols (.cols
  (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell (.cols .cell (.cols .cell
  .cell))) (.cols .cell .cell))))) (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols (.cols .cell (.cols (.cols .cell .cell) .cell))
  (.cols .cell .cell)))) (.cols (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell)) .cell)))) (.cols (.cols (.cols (.cols .cell (.cols .cell
  .cell)) .cell) (.cols .cell .cell)) (.cols .cell .cell)))], [(909379, 1029455079, 0), (910161, 1021076282, 0), (910899, 984548312, 0), (910926,
  969904113, 0), (910935, 950891582, 0), (910936, 944304657, 0), (910937, 928771311, 0), (910938, 3082156038, 0), (910939, 3094148013, 0), (910941,
  3104061712, 0), (910942, 3106453322, 0), (910953, 3121515177, 0), (910961, 3126299220, 0), (910975, 3131811552, 0)]),
  ([(1, .cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols .cell (.cols .cell
  (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell))))) (.cols (.cols (.cols (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell)))
  (.cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell)))) (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols (.cols .cell
  .gone) .gone) (.cols (.cols .gone .cell) (.cols .cell .cell)))) (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) (.cols (.cols
  .cell .cell) .cell))) (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell)))) (.cols (.cols (.cols .cell (.cols .cell .cell))
  (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell))) (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell
  .cell)))))], [(1434231, 1035193137, 0), (1436231, 1016387845, 0), (1436709, 984237252, 0), (1436743, 952657399, 0), (1436744, 947670387, 0),
  (1436745, 936353043, 0), (1436746, 3073557305, 0), (1436747, 3091280020, 0), (1436756, 3116316733, 0), (1436764, 3123306216, 0), (1436863,
  3146263806, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell)))], [(1960593, 1032298581, 0), (1961263, 1026437488, 0)]),
  ([(1, .cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell))], []),
  ([(1, .cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell) (.cols .cell .cell))], [(3010189, 1040091415, 0)]),
  ([(1, .cols .cell (.cols (.cols .cell .cell) .cell))], [(3532567, 1047611603, 0), (3534042, 1044128641, 0), (3534375, 1043334272, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], []),
  ([(1, .cols .cell (.cols .cell .cell))], [(4579609, 1052645158, 0)]),
  ([(1, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], [(6680289, 1053437392, 0)]),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([], [(8250823, 1058217237, 0)])]

theorem run4_14Sweep : Plane.slim ⟨100, 612, 246, 134, 10, 19, 752, byParts⟩ 4 12 33 10 9 4 4096 0 4 0 16 385023 389119 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12)] [(12, 1)] run4_14Hard run4_14Cuts 0 16 = true := by decide +kernel

theorem run4_14Table : hardAll true 68 0 run4_14Hard = true := by decide +kernel

theorem run4_14Codes : codes true 68 0 run4_14Cuts = true := by decide +kernel

def run4_15Hard : List Nat := []

def run4_15Cuts : Marks := [([(1, .cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) (.cols .cell .cell)))], []),
  ([(1, .cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell))], [(914286, 3186833539, 0), (915306, 3189741321, 0)]),
  ([(1, .cols (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell)) (.cols .cell (.cols .cell .cell)))], [(1437933, 3173865638, 0), (1440588,
  3188616089, 0), (1441587, 3191112437, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))) (.cols (.cols (.cols .cell .cell) (.cols .cell .cell))
  (.cols (.cols (.cols .cell .cell) (.cols .cell (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)))) (.cols (.cols (.cols .cell (.cols
  .cell .cell)) (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell .gone) .gone)) (.cols (.cols (.cols .cell .cell) (.cols .cell
  .cell)) (.cols .cell .cell)))) (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) .cell)))))) (.cols (.cols (.cols (.cols (.cols
  (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell (.cols .cell .cell))) (.cols .cell (.cols (.cols .cell .cell) .cell)))
  (.cols (.cols .cell .cell) (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell)))) (.cols (.cols .cell .cell) (.cols (.cols .cell .cell)
  .cell))) (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)))], [(1962203, 1007883230, 0), (1962252, 1005356453, 0), (1962276, 1003505696,
  0), (1962300, 1001654428, 0), (1962404, 988161036, 0), (1962410, 986307237, 0), (1962440, 972132471, 0), (1962442, 969659771, 0), (1962452,
  938652561, 0), (1962453, 3068967456, 0), (1962454, 3090450626, 0), (1962455, 3097869657, 0), (1962456, 3102815882, 0), (1962458, 3108246732, 0),
  (1962459, 3110719929, 0), (1962549, 3143827533, 0), (1962555, 3144755982, 0), (1962856, 3161344221, 0), (1964115, 3178718073, 0), (1965568,
  3186217038, 0), (1966041, 3188132211, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols .cell (.cols
  .cell (.cols (.cols .cell .cell) (.cols .cell (.cols (.cols .cell .cell) (.cols .cell .cell))))))) (.cols (.cols (.cols (.cols (.cols (.cols (.cols
  .cell .cell) (.cols (.cols .cell .cell) .gone)) (.cols (.cols (.cols .gone .cell) (.cols .cell .cell)) (.cols .cell .cell))) (.cols (.cols (.cols
  .cell .cell) (.cols .cell .cell)) (.cols .cell .cell))) (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols .cell .cell))) (.cols (.cols
  (.cols .cell .cell) .cell) .cell)) (.cols (.cols .cell .cell) .cell))))) (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols
  .cell (.cols .cell (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell))) (.cols (.cols (.cols .cell .cell) .cell) .cell))) (.cols (.cols
  .cell .cell) .cell)) (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell)))], [(2487513, 1017527092, 0), (2487696, 1012889423, 0), (2487728,
  1011638778, 0), (2487924, 1001303835, 0), (2488063, 965059677, 0), (2488068, 949441328, 0), (2488069, 940923107, 0), (2488070, 3044885445, 0),
  (2488071, 3088925558, 0), (2488072, 3097184554, 0), (2488073, 3102208211, 0), (2488075, 3108020330, 0), (2488077, 3112608880, 0), (2488079,
  3115120870, 0), (2488080, 3116376888, 0), (2488093, 3126634310, 0), (2488107, 3132189660, 0)]),
  ([(1, .cols (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))) .cell)) (.cols (.cols (.cols (.cols .cell
  (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell .cell) (.cols
  (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols .cell (.cols (.cols .cell .cell) .cell))) (.cols (.cols (.cols .cell (.cols .cell
  (.cols .cell .cell))) (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols (.cols (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) (.cols
  .cell .gone))) (.cols (.cols .gone (.cols .cell .cell)) (.cols (.cols .cell .cell) (.cols .cell .cell)))) (.cols (.cols (.cols .cell .cell) .cell)
  .cell))))))) (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell))) (.cols .cell .cell)) (.cols (.cols
  (.cols .cell .cell) .cell) .cell)) (.cols .cell .cell)) (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols .cell .cell)) .cell))) (.cols (.cols
  (.cols .cell .cell) .cell) .cell))))], [(3011471, 1033911725, 0), (3013462, 1001379423, 0), (3013549, 990669634, 0), (3013585, 978567579, 0),
  (3013604, 953688369, 0), (3013606, 938616998, 0), (3013607, 3070889381, 0), (3013608, 3091078047, 0), (3013609, 3098335783, 0), (3013612,
  3108708427, 0), (3013625, 3123787767, 0), (3013628, 3125700145, 0), (3013650, 3134338553, 0), (3013674, 3139665338, 0), (3013687, 3141738408, 0),
  (3013694, 3142854809, 0), (3013796, 3152430452, 0), (3014020, 3162227868, 0)])]

theorem run4_15Sweep : Plane.slim ⟨100, 612, 246, 134, 10, 19, 752, byParts⟩ 4 10 33 10 9 4 4096 0 4 0 16 389119 393215 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10)] [(12, 1)] run4_15Hard run4_15Cuts 0 6 = true := by decide +kernel

theorem run4_15Table : hardAll true 68 0 run4_15Hard = true := by decide +kernel

theorem run4_15Codes : codes true 68 0 run4_15Cuts = true := by decide +kernel

def run4_16Hard : List Nat := []

def run4_16Cuts : Marks := [([(1, .cols (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell) (.cols
  (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols (.cols .cell (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))))
  (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell)))))))], [(3536914, 1034165952, 0), (3537855, 1027218023, 0), (3538075, 1025025225, 0),
  (3538679, 1014059624, 0), (3538826, 1008143569, 0), (3538939, 1000544555, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols .cell (.cols .cell (.cols (.cols .cell (.cols (.cols .cell .cell) .cell))
  .cell))))], []),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols .cell .cell))], [(4583765, 1046918486, 0), (4586951, 1037986992, 0), (4587032,
  1037581078, 0)]),
  ([(1, .cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell)], []),
  ([(1, .cols (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))) .cell)], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], [(6157714, 1050197430, 0)]),
  ([], []),
  ([], []),
  ([(1, .cols .cell .cell)], []),
  ([], [(8254058, 1055624103, 0)])]

theorem run4_16Sweep : Plane.slim ⟨100, 612, 246, 134, 10, 19, 752, byParts⟩ 4 12 33 10 9 4 4096 0 4 0 16 389119 393215 [(0, 3), (0, 4), (0, 5), (0,
  6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12)] [(12, 1)] run4_16Hard run4_16Cuts 6 16 = true := by decide +kernel

theorem run4_16Table : hardAll true 68 0 run4_16Hard = true := by decide +kernel

theorem run4_16Codes : codes true 68 0 run4_16Cuts = true := by decide +kernel

def run4_17Hard : List Nat := []

def run4_17Cuts : Marks := [([], [(395154, 3199993966, 0)]),
  ([(1, .cols .cell .cell)], []),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) (.cols .cell (.cols (.cols .cell .cell) .cell)))], [(1969998, 3197202283,
  0)]),
  ([(1, .cols (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell))], []),
  ([(1, .cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols .cell .cell)) (.cols (.cols (.cols (.cols .cell (.cols .cell (.cols (.cols
  .cell (.cols .cell .cell)) .cell))) .cell) (.cols .cell .cell)) (.cols .cell .cell)))], [(3016694, 3186553564, 0), (3017641, 3189573831, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell (.cols
  (.cols .cell .cell) .cell)) (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols .cell .gone))))))) (.cols (.cols
  (.cols (.cols (.cols (.cols .gone (.cols .gone .cell)) (.cols (.cols .cell .cell) (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell)) (.cols
  (.cols .cell .cell) .cell)) (.cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell)))) (.cols (.cols (.cols .cell .cell) .cell) .cell))) (.cols
  (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell)) (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell)) (.cols (.cols (.cols .cell
  .cell) .cell) (.cols (.cols .cell .cell) .cell))) (.cols (.cols (.cols .cell .cell) .cell) .cell))], [(3538959, 998930946, 0), (3538970, 997842237,
  0), (3539014, 990738685, 0), (3539040, 983222984, 0), (3539060, 971030019, 0), (3539070, 945550020, 0), (3539071, 930647611, 0), (3539072,
  3082770501, 0), (3539073, 3095231568, 0), (3539074, 3100485245, 0), (3539084, 3120083403, 0), (3539090, 3124201884, 0), (3539115, 3134659286, 0),
  (3539164, 3143924161, 0), (3540377, 3175796361, 0), (3542017, 3186038882, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell))))
  (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)) (.cols (.cols (.cols
  .cell (.cols .cell .cell)) (.cols (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) (.cols .cell .gone))) (.cols (.cols .gone (.cols .cell
  .cell)) (.cols (.cols .cell .cell) .cell)))) (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)) (.cols .cell .cell))))) (.cols
  (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell .cell)) (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols (.cols
  .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell)))) (.cols (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell))
  (.cols .cell .cell)))) (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols .cell (.cols .cell .cell)))) (.cols (.cols (.cols .cell
  .cell) .cell) .cell)))], [(4063439, 1025519525, 0), (4064138, 1011847608, 0), (4064262, 1006786432, 0), (4064378, 996669209, 0), (4064434,
  985151260, 0), (4064437, 984168868, 0), (4064450, 978355697, 0), (4064469, 949272034, 0), (4064470, 940148164, 0), (4064471, 3065218537, 0),
  (4064472, 3090573246, 0), (4064475, 3106247664, 0), (4064476, 3108868656, 0), (4064477, 3111489679, 0), (4064479, 3114452696, 0), (4064504,
  3131421308, 0), (4064565, 3144380074, 0), (4064602, 3148088553, 0), (4065264, 3170435428, 0), (4065582, 3173958430, 0), (4065658, 3174747544, 0),
  (4065885, 3177108926, 0)])]

theorem run4_17Sweep : Plane.slim ⟨100, 612, 246, 134, 10, 19, 752, byParts⟩ 4 12 33 10 9 4 4096 0 4 0 16 393215 397311 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12)] [(12, 1)] run4_17Hard run4_17Cuts 0 8 = true := by decide +kernel

theorem run4_17Table : hardAll true 68 0 run4_17Hard = true := by decide +kernel

theorem run4_17Codes : codes true 68 0 run4_17Cuts = true := by decide +kernel

end AsIf.Digamma
