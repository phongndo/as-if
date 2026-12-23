import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run10. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run10_23Hard : List Nat := []

def run10_23Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(5980424, 1108972448, 16)]),
  ([], []),
  ([], []),
  ([(13, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([], []),
  ([], []),
  ([], [(7504237, 1106178362, 11)]),
  ([], []),
  ([], []),
  ([], [])]

theorem run10_23Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 6 33 10 6 7 254207 0 10 5 1024 239 831 [(5, 2), (5, 3), (5, 4), (5,
  5), (5, 6)] [(4, 5), (5, 10), (6, 3)] run10_23Hard run10_23Cuts 16 32 = true := by decide +kernel

theorem run10_23Table : hardAll true 74 0 run10_23Hard = true := by decide +kernel

theorem run10_23Codes : codes true 74 0 run10_23Cuts = true := by decide +kernel

def run10_24Hard : List Nat := []

def run10_24Cuts : Marks := [([], [(4195862, 1094665433, 2), (4228150, 1097336117, 8)]),
  ([], []),
  ([], []),
  ([], []),
  ([(10, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], [(6259639, 1098611887, 10)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7644460, 1095998621, 4)]),
  ([], []),
  ([], [])]

theorem run10_24Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 7 33 10 6 7 254207 0 10 5 1024 831 1919 [(5, 5), (5, 6), (5, 7)] [(6,
  7), (7, 5)] run10_24Hard run10_24Cuts 16 32 = true := by decide +kernel

theorem run10_24Table : hardAll true 74 0 run10_24Hard = true := by decide +kernel

theorem run10_24Codes : codes true 74 0 run10_24Cuts = true := by decide +kernel

def run10_25Hard : List Nat := []

def run10_25Cuts : Marks := [([], []),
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
  ([], [(7776169, 1093608386, 6)]),
  ([], []),
  ([], [])]

theorem run10_25Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 8 33 10 6 7 254207 0 10 5 1024 1919 3071 [(5, 7), (5, 8)] [(7, 5), (8,
  2)] run10_25Hard run10_25Cuts 16 32 = true := by decide +kernel

theorem run10_25Table : hardAll true 74 0 run10_25Hard = true := by decide +kernel

theorem run10_25Codes : codes true 74 0 run10_25Cuts = true := by decide +kernel

def run10_26Hard : List Nat := []

def run10_26Cuts : Marks := [([], [(4222933, 1089242598, 1), (4328454, 1091190856, 4)]),
  ([(3, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(2, .cols .cell .cell)], []),
  ([(3, .cols .cell (.cols (.cols (.cols .cell (.cols (.rows .cell (.cols .cell (.rows .cell (.cols .cell (.rows .cell .cell))))) .cell)) .cell)
  .cell))], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run10_26Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 8 33 10 6 7 254207 0 10 5 1024 3071 4351 [(2, 1), (3, 1), (3, 2), (4,
  2), (4, 3), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8)] [(8, 5)] run10_26Hard run10_26Cuts 16 32 = true := by decide +kernel

theorem run10_26Table : hardAll true 74 0 run10_26Hard = true := by decide +kernel

theorem run10_26Codes : codes true 74 0 run10_26Cuts = true := by decide +kernel

def run10_27Hard : List Nat := [5920173, 6550694]

def run10_27Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(5404095, 1085153119, 1)]),
  ([], [(5567430, 1086787463, 3)]),
  ([], []),
  ([], [(6198126, 1087132796, 3)]),
  ([], []),
  ([], []),
  ([], [(7058549, 1086477009, 2)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(8189218, 1086074452, 1)])]

theorem run10_27Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 8 33 10 6 7 254207 0 10 5 1024 4351 5759 [(5, 7), (5, 8)] [(8, 5), (7,
  1)] run10_27Hard run10_27Cuts 16 32 = true := by decide +kernel

theorem run10_27Table : hardAll true 74 0 run10_27Hard = true := by decide +kernel

theorem run10_27Codes : codes true 74 0 run10_27Cuts = true := by decide +kernel

def run10_28Hard : List Nat := []

def run10_28Cuts : Marks := [([], []),
  ([], [(4634375, 1083764626, 6)]),
  ([(5, .cols .cell .cell)], []),
  ([(4, .cols (.cols .cell .cell) .cell)], [(5232596, 1082925681, 5)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(1, .cols .cell .cell)], [(6518991, 1081384351, 3)]),
  ([(4, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([], [(7207516, 1075716789, 0)]),
  ([], []),
  ([], [(7731393, 1081879226, 3), (7764307, 1080034643, 2)]),
  ([], []),
  ([], [(8337953, 1077050339, 0)])]

theorem run10_28Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 7 33 10 6 7 254207 0 10 5 1024 5759 6783 [(5, 5), (5, 6), (5, 7)] [(7,
  8)] run10_28Hard run10_28Cuts 16 32 = true := by decide +kernel

theorem run10_28Table : hardAll true 74 0 run10_28Hard = true := by decide +kernel

theorem run10_28Codes : codes true 74 0 run10_28Cuts = true := by decide +kernel

def run10_29Hard : List Nat := []

def run10_29Cuts : Marks := [([(1, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols .cell (.cols .cell (.cols .cell .cell))))], [(4332324, 1067620588, 2)]),
  ([], []),
  ([(1, .cols .cell .cell), (2, .cols .cell .cell)], [(4815728, 1062789885, 1)]),
  ([], [(5102523, 1052137394, 0)]),
  ([], [(5282744, 1053312803, 0)]),
  ([(1, .cols (.cols .cell .cell) .cell)], [(5569455, 1056177459, 0)]),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols .cell (.cols .cell (.cols .cell .cell)))], []),
  ([(1, .cols .cell .cell), (4, .cols .cell (.cols (.cols .cell .cell) .cell))], [(6257460, 1068026219, 2)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))], [(6331074, 1073225445, 3), (6355742, 1069144797, 2)]),
  ([], [(6732675, 1062984468, 0)]),
  ([(1, .cols .cell (.cols .cell .cell))], [(7027545, 1066587281, 1)]),
  ([(4, .cols .cell (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) .cell))], [(7199660, 1058781479, 0)]),
  ([(2, .cols .cell .cell)], []),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell)], [(7822228, 1062236051, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell), (4, .cols .cell .cell)], []),
  ([(3, .cols .cell .cell)], [])]

theorem run10_29Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 7 33 10 6 7 254207 0 10 5 1024 6783 7103 [(5, 2), (5, 3), (5, 4), (5,
  5), (5, 6), (5, 7)] [(7, 1), (6, 3)] run10_29Hard run10_29Cuts 16 32 = true := by decide +kernel

theorem run10_29Table : hardAll true 74 0 run10_29Hard = true := by decide +kernel

theorem run10_29Codes : codes true 74 0 run10_29Cuts = true := by decide +kernel

def run10_30Hard : List Nat := []

def run10_30Cuts : Marks := [([(1, .cols (.cols .cell (.cols (.cols (.cols (.rows .cell .cell) .cell) .cell) (.cols .cell (.cols (.rows .cell .cell) (.rows (.cols .cell (.rows
  .cell (.rows .cell (.rows .cell .cell)))) .cell))))) (.cols (.cols (.cols (.cols (.rows (.cols .cell (.rows .cell .cell)) (.cols .cell .cell))
  (.rows (.cols (.rows (.rows (.rows .cell (.rows .cell .cell)) .cell) (.rows .cell .cell)) (.rows (.rows (.rows .cell .cell) .cell) (.rows (.rows
  (.rows .cell .cell) (.rows .gone .cell)) (.rows .cell .cell)))) (.cols (.rows .cell .cell) (.rows (.rows .cell .cell) .cell)))) (.cols (.rows (.cols
  (.rows (.rows (.rows .cell .cell) .cell) .cell) .cell) (.cols (.rows (.rows .cell (.rows (.rows .cell .cell) (.rows .gone .cell))) (.rows (.rows
  (.rows .cell .cell) .cell) .cell)) .cell)) (.rows .cell (.cols .cell .cell)))) (.cols (.cols .cell .cell) (.cols .cell .cell))) (.cols .cell
  .cell)))], [(4258786, 3137364988, 0), (4283362, 3080363083, 0), (4373477, 3162902515, 0), (4381667, 3099285509, 0), (4389859, 974168843, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols .cell (.rows (.cols .cell (.rows .cell .cell)) .cell)) .cell) .cell) .cell) (.cols (.cols (.cols (.cols (.rows
  .cell .cell) (.rows .cell (.cols (.rows .cell .cell) (.rows .cell .cell)))) (.cols (.rows (.cols (.rows .cell .cell) (.rows (.rows (.rows .cell
  (.rows .cell .cell)) (.rows (.rows .cell .cell) .cell)) (.rows .cell .cell))) (.cols .cell (.rows .cell .cell))) (.rows (.cols (.rows .cell (.rows
  .cell (.rows .cell (.rows .cell .cell)))) (.rows .cell .cell)) (.cols (.rows (.rows (.rows (.rows .cell .cell) .cell) (.rows .cell .cell)) (.rows
  .cell .cell)) (.rows .cell (.rows (.rows .cell (.rows .cell .gone)) (.rows (.rows .cell .cell) .cell))))))) (.cols (.cols (.rows (.cols (.rows .cell
  (.rows .cell (.rows .cell (.rows .cell .cell)))) .cell) (.cols (.rows (.rows .cell .cell) .cell) .cell)) .cell) (.cols .cell .cell))) (.cols (.cols
  (.cols .cell (.rows .cell .cell)) .cell) .cell)))], [(4471780, 3127120944, 0), (4488164, 970138726, 0), (4537315, 1011152266, 0), (4545519,
  3181899966, 0), (4553687, 1037627530, 0), (4578277, 3119245472, 0), (4586469, 960378701, 0), (4611044, 1008871427, 0), (4684773, 1006449018, 0),
  (4684774, 3102314054, 0), (4692966, 973535083, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols (.cols (.cols .cell (.rows .cell .cell)) (.cols (.rows .cell .cell) (.rows
  (.cols (.rows .cell .cell) (.rows (.rows (.rows .cell (.rows .cell .cell)) (.rows .cell .cell)) .cell)) (.cols .cell (.rows .cell .cell))))) (.cols
  (.cols (.rows (.cols (.rows (.rows .cell (.rows .cell (.rows .cell .cell))) (.rows (.rows (.rows .cell .cell) (.rows .cell .cell)) (.rows .cell
  .cell))) (.rows .cell .cell)) (.cols (.rows (.rows .cell .cell) .cell) (.rows (.rows (.rows .cell .cell) (.rows (.rows .cell .cell) .cell)) (.rows
  (.rows .cell .cell) .cell)))) (.rows (.cols .cell (.rows .cell .cell)) (.cols (.rows .cell .cell) .cell))) (.cols .cell (.rows .cell .cell))))
  (.cols (.cols (.cols .cell .cell) .cell) .cell)))], [(4750285, 1044999601, 0), (4758506, 3168066634, 0), (4807616, 1050170467, 0), (4856797,
  1034549960, 0), (4889576, 3113785988, 0), (4905960, 980868113, 0), (4922356, 3183422407, 0)])]

theorem run10_30Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 4 33 10 6 7 254207 0 10 5 1024 7103 7167 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (4, 1), (5, 1), (5, 2), (5, 3), (5, 4)] [(6, 1)] run10_30Hard run10_30Cuts 16 19 = true := by decide +kernel

theorem run10_30Table : hardAll true 74 0 run10_30Hard = true := by decide +kernel

theorem run10_30Codes : codes true 74 0 run10_30Cuts = true := by decide +kernel

def run10_31Hard : List Nat := []

def run10_31Cuts : Marks := [([(1, .cols (.cols .cell (.cols .cell (.cols (.cols .cell (.rows (.cols (.rows .cell (.rows .cell .cell)) .cell) .cell)) .cell))) (.cols (.cols
  (.cols (.cols (.rows .cell .cell) .cell) (.cols .cell (.rows .cell (.cols .cell .cell)))) (.cols (.cols (.rows (.cols .cell (.rows .cell (.rows
  .cell .cell))) (.cols (.rows .cell .cell) .cell)) (.rows (.cols (.rows (.rows (.rows (.rows .cell .cell) (.rows .cell .cell)) (.rows (.rows .cell
  .cell) .cell)) (.rows (.rows (.rows .cell .cell) .cell) .cell)) (.rows .cell (.rows .cell (.rows .cell (.rows .cell .cell))))) (.cols (.rows .cell
  .cell) (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell) (.rows .cell .cell))))) (.cols (.rows (.cols (.rows .cell (.rows .cell (.rows .cell
  (.rows .cell .cell)))) .cell) (.cols (.rows (.rows .cell .cell) (.rows (.rows .cell (.rows .cell .cell)) (.rows (.rows .cell .cell) .cell))) .cell))
  (.rows (.cols .cell .cell) (.cols (.rows .cell (.rows .cell (.rows .cell .cell))) .cell))))) (.cols (.cols (.cols .cell .cell) (.cols (.rows .cell
  (.cols (.rows .cell (.rows .cell .cell)) .cell)) .cell)) (.cols .cell (.cols (.rows .cell (.cols .cell .cell)) .cell)))))], [(4996073, 3108168463,
  0), (5200875, 3126080724, 0), (5209067, 3109624517, 0)]),
  ([(1, .cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols (.cols (.cols .cell (.cols .cell (.rows .cell (.cols (.rows (.rows .cell (.rows
  .cell .cell)) .cell) .cell)))) (.cols (.cols (.rows .cell .cell) (.rows (.cols (.rows .cell .cell) (.rows .cell .cell)) .cell)) (.cols (.rows (.cols
  (.rows (.rows .cell .cell) (.rows .cell .cell)) (.rows .cell (.rows (.rows (.rows .cell .cell) (.rows .cell .cell)) (.rows (.rows .cell .cell)
  .cell)))) (.cols .cell (.rows (.rows .cell .cell) (.rows (.rows .cell .cell) .cell)))) (.rows (.cols .cell .cell) (.cols (.rows (.rows (.rows .cell
  .cell) (.rows .cell (.rows .gone .cell))) (.rows (.rows .cell .cell) (.rows .cell .cell))) (.rows .cell .cell)))))) (.cols (.cols (.cols (.rows
  .cell (.cols .cell .cell)) .cell) .cell) (.cols .cell (.cols .cell (.rows .cell (.cols .cell .cell)))))))], [(5389295, 3164223089, 0), (5397490,
  3173838082, 0), (5430253, 948046558, 0), (5503982, 3139992317, 0)]),
  ([(1, .cols (.cols .cell .cell) (.cols (.cols .cell (.cols (.cols .cell .cell) (.cols (.rows (.cols (.rows .cell .cell) .cell) .cell) (.rows (.cols
  (.rows (.rows .cell .cell) .cell) (.rows (.rows (.rows .cell (.rows .cell .cell)) (.rows (.rows .cell .cell) .cell)) (.rows (.rows .cell .cell)
  .cell))) (.cols (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell) .cell) (.rows .cell .cell)))))) (.cols (.cols (.cols (.rows (.cols (.rows
  .cell .cell) (.rows (.rows .cell .cell) .cell)) (.cols (.rows (.rows (.rows (.rows .cell .gone) (.rows .cell .cell)) (.rows .cell .cell)) (.rows
  (.rows (.rows .cell .cell) .cell) (.rows .cell .cell))) (.rows .cell (.rows .cell (.rows .cell (.rows .cell .cell)))))) (.rows (.cols .cell .cell)
  (.cols (.rows (.rows (.rows .cell (.rows .cell .cell)) .cell) .cell) .cell))) (.cols .cell .cell)) (.cols .cell .cell))))], [(5536746, 1023479321,
  0), (5536750, 3110213015, 0), (5544915, 1045901431, 0), (5651439, 932275652, 0), (5675998, 1040876189, 0), (5700599, 3178812426, 0), (5757936,
  3117860719, 0), (5766128, 959532325, 0)])]

theorem run10_31Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 4 33 10 6 7 254207 0 10 5 1024 7103 7167 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (4, 1), (5, 1), (5, 2), (5, 3), (5, 4)] [(6, 1)] run10_31Hard run10_31Cuts 19 22 = true := by decide +kernel

theorem run10_31Table : hardAll true 74 0 run10_31Hard = true := by decide +kernel

theorem run10_31Codes : codes true 74 0 run10_31Cuts = true := by decide +kernel

def run10_32Hard : List Nat := [6003695]

def run10_32Cuts : Marks := [([(1, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell (.cols (.cols .cell (.rows (.cols (.rows .cell (.rows (.rows .cell
  .cell) .cell)) .cell) .cell)) (.cols (.rows .cell .cell) (.rows (.cols .cell (.rows (.rows .cell .cell) .cell)) .cell)))) (.cols (.cols (.cols
  (.rows (.cols (.rows .cell (.rows .cell (.rows .cell .cell))) (.rows (.rows (.rows (.rows .cell .cell) (.rows .cell .cell)) (.rows .cell .cell))
  .cell)) (.cols .cell .cell)) (.rows (.cols (.rows (.rows (.rows .cell .cell) .cell) (.rows (.rows .cell (.rows .cell .cell)) (.rows (.rows .cell
  .cell) (.rows .cell .cell)))) (.rows .cell (.rows .cell .cell))) (.cols (.rows (.rows (.rows .cell .cell) .cell) .cell) (.rows .cell (.rows (.rows
  .cell (.rows .cell .cell)) (.rows (.rows .cell .cell) .cell)))))) (.cols (.rows .cell (.cols (.rows .cell (.rows .cell (.rows .cell .cell))) (.rows
  .cell .cell))) (.rows (.cols .cell .cell) .cell))) (.cols (.cols (.rows .cell (.cols .cell (.rows .cell .cell))) .cell) .cell))))], [(5774320,
  977531859, 0), (5880817, 964452678, 0), (5921777, 994808284, 0), (5970932, 3163533971, 0), (5979122, 3127742246, 0), (5995506, 963934137, 0)]),
  ([(1, .cols .cell (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) (.cols .cell (.rows .cell .cell)))) (.cols (.cols (.cols
  (.rows .cell .cell) (.rows (.cols (.rows .cell .cell) (.rows (.rows (.rows .cell .cell) .cell) (.rows (.rows .cell .cell) .cell))) (.cols .cell
  .cell))) (.cols (.rows (.cols (.rows (.rows .cell (.rows .cell .cell)) (.rows (.rows (.rows .cell .cell) (.rows .cell .cell)) (.rows .cell .cell)))
  (.rows .cell .cell)) (.cols (.rows (.rows .cell (.rows .cell .cell)) .cell) (.rows (.rows .cell (.rows .cell (.rows .cell .gone))) (.rows (.rows
  (.rows .cell .cell) .cell) .cell)))) (.rows (.cols (.rows .cell .cell) .cell) (.cols (.rows .cell (.rows .cell (.rows .cell (.rows .cell .cell))))
  .cell)))) (.cols (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols .cell .cell)))))], [(6052829, 1043168583, 0), (6102003, 3118132857, 0),
  (6175729, 1017741683, 0), (6224883, 1006860341, 0), (6224884, 3078741072, 0)]),
  ([(1, .cols .cell (.cols (.cols .cell .cell) (.cols (.cols (.cols .cell (.rows .cell .cell)) (.cols (.rows (.cols (.rows .cell (.rows .cell .cell))
  (.rows (.rows (.rows .cell .cell) .cell) (.rows (.rows .cell .cell) .cell))) .cell) (.rows (.cols (.rows (.rows .cell (.rows (.rows .cell .cell)
  (.rows .cell .cell))) (.rows (.rows .cell .cell) .cell)) (.rows .cell .cell)) (.cols (.rows .cell .cell) (.rows (.rows .cell (.rows (.rows .gone
  .cell) (.rows .cell .cell))) (.rows (.rows .cell .cell) .cell)))))) (.cols (.cols (.rows (.cols .cell .cell) (.cols (.rows .cell .cell) .cell))
  .cell) (.cols (.rows .cell (.cols .cell .cell)) .cell)))))], [(6306771, 1049024489, 0), (6331359, 1043412230, 0), (6355930, 1046112173, 0),
  (6364127, 1043561413, 0), (6372329, 1036517754, 0), (6388727, 3159769407, 0), (6462454, 3079903973, 0), (6470646, 973858995, 0)])]

theorem run10_32Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 5 33 10 6 7 254207 0 10 5 1024 7103 7167 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (4, 1), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5)] [(6, 1)] run10_32Hard run10_32Cuts 22 25 = true := by decide +kernel

theorem run10_32Table : hardAll true 74 0 run10_32Hard = true := by decide +kernel

theorem run10_32Codes : codes true 74 0 run10_32Cuts = true := by decide +kernel

def run10_33Hard : List Nat := [6609911]

def run10_33Cuts : Marks := [([(1, .cols .cell (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols (.rows .cell .cell) (.rows (.cols (.rows .cell (.rows .cell .cell)) (.rows
  .cell (.rows .cell .cell))) (.cols .cell (.rows .cell .cell))))) (.cols (.cols (.rows (.cols (.rows (.rows (.rows (.rows .cell .cell) (.rows .cell
  .cell)) (.rows (.rows .cell .cell) .cell)) (.rows (.rows .cell .cell) .cell)) (.rows .cell (.rows .cell .cell))) (.cols (.rows .cell (.rows .cell
  .cell)) (.rows (.rows (.rows (.rows .cell .cell) (.rows .cell .cell)) (.rows .cell (.rows .cell .cell))) (.rows .cell .cell)))) (.rows (.cols .cell
  .cell) (.cols (.rows (.rows (.rows .cell (.rows .cell .cell)) .cell) (.rows .cell (.rows .cell (.rows .cell .cell)))) .cell))) (.cols (.rows .cell
  (.cols .cell .cell)) .cell)))))], [(6585335, 957275779, 0), (6691831, 1005363230, 0), (6732794, 3161198785, 0)]),
  ([(1, .cols (.cols .cell .cell) (.cols (.cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell (.cols (.rows .cell .cell)
  (.rows .cell .cell))) (.cols (.cols (.rows (.cols (.rows .cell .cell) (.rows (.rows .cell .cell) .cell)) .cell) (.rows (.cols (.rows (.rows (.rows
  (.rows .cell .gone) (.rows .cell .cell)) (.rows .cell .cell)) (.rows (.rows (.rows .cell .cell) .cell) .cell)) (.rows .cell (.rows .cell .cell)))
  (.cols (.rows .cell .cell) (.rows (.rows (.rows (.rows .gone .cell) .cell) (.rows .cell .cell)) (.rows .cell .cell))))) (.cols (.rows (.cols .cell
  .cell) (.cols (.rows .cell (.rows .cell (.rows .cell (.rows .cell .gone)))) .cell)) .cell)))))], [(6822905, 3115456925, 0), (6831097, 961557005, 0),
  (6929402, 3133392093, 0), (6953978, 954515001, 0), (6953980, 3162810251, 0), (6962170, 975731884, 0), (7019500, 1039090691, 0), (7060475,
  3130175686, 0), (7076858, 1006924620, 0), (7076859, 3094970708, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.rows .cell (.cols .cell .cell)))))) (.cols .cell (.cols (.cols .cell (.cols (.rows
  .cell (.cols .cell (.rows .cell .cell))) .cell)) (.cols (.cols (.rows .cell (.cols .cell (.rows .cell .cell))) (.rows (.cols .cell (.rows .cell
  .cell)) (.cols (.rows .cell (.rows .cell (.rows .cell .cell))) .cell))) (.cols (.rows (.cols (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell)
  (.rows (.rows .cell .cell) .cell)) (.rows .cell (.rows .cell (.rows (.rows .cell .cell) (.rows .cell .gone))))) (.cols (.rows .cell .cell) (.rows
  (.rows (.rows (.rows .cell .cell) (.rows .cell .cell)) .cell) .cell))) (.rows (.cols .cell .cell) (.cols (.rows .cell (.rows (.rows .cell .cell)
  (.rows (.rows .cell .cell) (.rows .gone .cell)))) .cell)))))))], [(7191548, 3126461701, 0), (7199725, 1039585657, 0), (7207932, 962968221, 0),
  (7273469, 3145110784, 0), (7306237, 3134933888, 0), (7330811, 1015342863, 0), (7330813, 3101968743, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell (.cols .cell (.cols (.rows .cell .cell) .cell))) (.cols .cell (.cols (.cols (.rows
  .cell .cell) (.rows .cell .cell)) (.cols (.rows (.cols (.rows (.rows .cell .cell) .cell) (.rows .cell .cell)) .cell) (.rows (.cols (.rows (.rows
  (.rows (.rows .cell .cell) .cell) .cell) (.rows .cell .cell)) (.rows .cell (.rows .cell (.rows (.rows .cell .cell) (.rows .gone .cell))))) (.cols
  (.rows .cell .cell) (.rows (.rows (.rows .cell .cell) .cell) .cell))))))))], [(7355359, 1047924245, 0), (7445479, 1044117849, 0), (7461881,
  1025972990, 0), (7461886, 914444176, 0), (7592941, 1041557914, 0)]),
  ([(1, .cols .cell (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols .cell (.cols (.cols .cell (.rows .cell (.cols .cell .cell))) (.cols
  (.rows (.cols (.rows (.rows .cell .cell) .cell) .cell) .cell) (.rows (.cols .cell (.rows .cell .cell)) .cell))))))], [])]

theorem run10_33Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 5 33 10 6 7 254207 0 10 5 1024 7103 7167 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (4, 1), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5)] [(6, 1)] run10_33Hard run10_33Cuts 25 30 = true := by decide +kernel

theorem run10_33Table : hardAll true 74 0 run10_33Hard = true := by decide +kernel

theorem run10_33Codes : codes true 74 0 run10_33Cuts = true := by decide +kernel

def run10_34Hard : List Nat := []

def run10_34Cuts : Marks := [([(1, .cols .cell (.cols .cell (.cols (.cols (.cols (.rows .cell .cell) .cell) .cell) (.cols .cell (.cols (.cols .cell (.rows .cell .cell)) (.cols
  .cell .cell))))))], []),
  ([(1, .cols .cell (.cols (.cols (.cols .cell (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) .cell)) .cell) (.cols .cell .cell)))], [(8240117,
  1039661586, 0)])]

theorem run10_34Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 5 33 10 6 7 254207 0 10 5 1024 7103 7167 [(3, 0), (4, 0), (4, 1), (5,
  0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5)] [(6, 1)] run10_34Hard run10_34Cuts 30 32 = true := by decide +kernel

theorem run10_34Table : hardAll true 74 0 run10_34Hard = true := by decide +kernel

theorem run10_34Codes : codes true 74 0 run10_34Cuts = true := by decide +kernel

def run10_35Hard : List Nat := []

def run10_35Cuts : Marks := [([(1, .cols (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell))], []),
  ([(1, .cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell (.cols .cell .cell)))], [(4545568, 3204146185, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)) .cell)], []),
  ([(1, .cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell .cell)))], [(5176351, 3202256002, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) (.cols .cell (.cols (.cols .cell .cell) .cell)))], []),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) .cell) .cell)], []),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)) .cell)], [(5880872, 3203214233, 0), (6011953, 3205029559, 0)]),
  ([(1, .cols (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols (.cols .cell .cell) (.cols (.cols (.cols .cell .cell) .cell) .cell)))], [(6241306,
  3198264509, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) .cell) (.cols .cell (.cols .cell (.cols .cell .cell))))], []),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) .cell) (.cols .cell .cell))], [(6765615, 3203294808, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) .cell) .cell) .cell) (.cols .cell .cell)) (.cols .cell (.cols
  (.cols .cell (.cols .cell (.cols .cell .cell))) .cell)))], []),
  ([(1, .cols (.cols (.cols (.cols (.cols .cell (.rows .cell (.cols .cell .cell))) (.cols (.rows .cell (.cols .cell (.rows (.rows .cell (.rows .cell
  .cell)) .cell))) .cell)) (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell .cell))], [(7240703, 3166061497, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols (.rows (.cols .cell .cell) (.cols (.rows (.rows (.rows .cell .cell) .cell) (.rows .cell (.rows .cell (.rows
  .gone .cell)))) (.rows (.rows (.rows .cell .cell) .cell) (.rows .cell (.rows .cell (.rows .cell .cell)))))) (.rows .cell .cell)) (.cols (.rows .cell
  .cell) .cell)) (.cols .cell .cell)) (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell))], [(7461899, 3185368515, 0), (7568389, 3176208741, 0),
  (7576575, 3129086604, 0), (7592959, 940225696, 0), (7601154, 3167086177, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols (.rows (.cols (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell) (.rows (.rows .cell .cell) .cell)) (.rows
  .cell (.rows (.rows .cell (.rows .cell .cell)) (.rows (.rows .cell .cell) (.rows .gone .cell))))) (.cols (.rows .cell .cell) (.rows (.rows (.rows
  .cell .cell) (.rows .cell .cell)) (.rows .cell .cell)))) (.rows (.cols .cell .cell) (.cols (.rows .cell (.rows .cell (.rows .cell (.rows .gone
  .cell)))) .cell))) (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell)) (.cols (.cols .cell (.cols .cell .cell)) .cell)) (.cols .cell (.cols
  .cell .cell)))], [(7724032, 3081299923, 0), (7732224, 973069801, 0), (7732228, 3171240438, 0), (7740416, 981633514, 0), (7814145, 3140456379, 0),
  (7855105, 3106028424, 0), (7863297, 968304783, 0)])]

theorem run10_35Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 5 33 10 6 7 254207 0 10 5 1024 7167 7231 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (4, 1), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5)] [(6, 1)] run10_35Hard run10_35Cuts 16 30 = true := by decide +kernel

theorem run10_35Table : hardAll true 74 0 run10_35Hard = true := by decide +kernel

theorem run10_35Codes : codes true 74 0 run10_35Cuts = true := by decide +kernel

end AsIf.Digamma
