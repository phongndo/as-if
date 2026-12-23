import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run11. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run11_22Hard : List Nat := [5682698]

def run11_22Cuts : Marks := [([], [(4617490, 1092721363, 3)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run11_22Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 7 33 10 7 8 520319 0 11 7 2048 1151 1791 [(7, 6), (7, 7)] [(6, 2), (7,
  4)] run11_22Hard run11_22Cuts 8 16 = true := by decide +kernel

theorem run11_22Table : hardAll true 75 0 run11_22Hard = true := by decide +kernel

theorem run11_22Codes : codes true 75 0 run11_22Cuts = true := by decide +kernel

def run11_23Hard : List Nat := [4299101]

def run11_23Cuts : Marks := [([], []),
  ([], [(4995356, 1089253626, 0), (5011263, 1091107938, 4)]),
  ([], []),
  ([], []),
  ([], []),
  ([(3, .cols .cell (.cols .cell (.cols .cell (.cols (.rows .cell .cell) .cell))))], [(6826137, 1090204001, 1)]),
  ([], []),
  ([], [])]

theorem run11_23Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 7 33 10 7 8 520319 0 11 7 2048 1791 2431 [(6, 3), (7, 3), (7, 4), (7,
  5), (7, 6), (7, 7)] [(7, 5)] run11_23Hard run11_23Cuts 8 16 = true := by decide +kernel

theorem run11_23Table : hardAll true 75 0 run11_23Hard = true := by decide +kernel

theorem run11_23Codes : codes true 75 0 run11_23Cuts = true := by decide +kernel

def run11_24Hard : List Nat := []

def run11_24Cuts : Marks := [([], [(4582144, 1086243900, 3)]),
  ([], []),
  ([], [(5639030, 1085487457, 2)]),
  ([], [(5864064, 1087322176, 4)]),
  ([], []),
  ([], [(6822325, 1088685339, 6)]),
  ([], [(7855032, 1085219781, 1)]),
  ([], [])]

theorem run11_24Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 7 33 10 7 8 520319 0 11 7 2048 2431 3071 [(7, 6), (7, 7)] [(7, 3), (6,
  4)] run11_24Hard run11_24Cuts 8 16 = true := by decide +kernel

theorem run11_24Table : hardAll true 75 0 run11_24Hard = true := by decide +kernel

theorem run11_24Codes : codes true 75 0 run11_24Cuts = true := by decide +kernel

def run11_25Hard : List Nat := []

def run11_25Cuts : Marks := [([(1, .cols .cell .cell), (2, .cols .cell .cell)], []),
  ([(1, .cols .cell (.cols .cell .cell))], [(5033424, 1067332310, 0)]),
  ([(2, .cols .cell .cell), (6, .cols .cell .cell)], [(5668172, 1077048840, 3)]),
  ([(2, .cols (.cols .cell .cell) .cell)], [(6225318, 1072621175, 1)]),
  ([(2, .cols .cell .cell), (5, .cols .cell .cell)], []),
  ([(1, .cols .cell .cell), (5, .cols .cell .cell)], []),
  ([], []),
  ([], [(8048055, 1071828970, 1)])]

theorem run11_25Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 6 33 10 7 8 520319 0 11 7 2048 3071 3551 [(7, 3), (7, 4), (7, 5), (7,
  6)] [(6, 6), (5, 3)] run11_25Hard run11_25Cuts 8 16 = true := by decide +kernel

theorem run11_25Table : hardAll true 75 0 run11_25Hard = true := by decide +kernel

theorem run11_25Codes : codes true 75 0 run11_25Cuts = true := by decide +kernel

def run11_26Hard : List Nat := []

def run11_26Cuts : Marks := [([], []),
  ([], [(4771304, 1063150777, 0), (5119460, 1064594271, 0)]),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([], [(5889527, 1060618664, 0)]),
  ([], []),
  ([], []),
  ([], [(7372277, 1062808290, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell (.cols .cell (.rows (.cols (.rows (.rows .cell .cell) .cell) .cell) .cell)))) .cell)], [(8072678, 1066381658,
  0)])]

theorem run11_26Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 5 33 10 7 8 520319 0 11 7 2048 3551 3583 [(4, 0), (5, 0), (6, 0), (6,
  1), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5)] [(5, 1)] run11_26Hard run11_26Cuts 8 16 = true := by decide +kernel

theorem run11_26Table : hardAll true 75 0 run11_26Hard = true := by decide +kernel

theorem run11_26Codes : codes true 75 0 run11_26Cuts = true := by decide +kernel

def run11_27Hard : List Nat := []

def run11_27Cuts : Marks := [([(1, .cols (.cols .cell (.cols (.cols .cell (.rows .cell .cell)) .cell)) (.cols (.cols .cell (.cols .cell (.rows (.cols .cell .cell) .cell))) (.cols
  (.cols (.rows (.cols .cell .cell) .cell) (.rows (.cols (.rows .cell (.rows .cell .cell)) (.rows (.rows (.rows (.rows (.rows .cell .cell) .cell)
  (.rows (.rows (.rows .cell .cell) .gone) (.rows (.rows .cell .cell) .cell))) (.rows (.rows .cell .cell) .cell)) (.rows (.rows (.rows (.rows .cell
  .cell) .cell) .cell) .cell))) (.cols (.rows (.rows (.rows .cell .cell) .cell) .cell) (.rows (.rows .cell .cell) (.rows .cell (.rows .cell
  .cell)))))) (.cols (.rows (.cols (.rows .cell (.rows (.rows .cell .cell) (.rows .cell .cell))) (.rows (.rows .cell .cell) .cell)) (.cols (.rows
  (.rows (.rows (.rows (.rows .cell (.rows .cell .gone)) (.rows (.rows .cell .cell) .cell)) (.rows .cell .cell)) (.rows (.rows .cell .cell) (.rows
  .cell (.rows .cell .cell)))) (.rows .cell .cell)) (.rows (.rows .cell (.rows (.rows .cell .cell) .cell)) (.rows (.rows (.rows .cell (.rows (.rows
  .cell .cell) .cell)) .cell) (.rows (.rows .cell .cell) (.rows (.rows .cell (.rows .cell .cell)) (.rows (.rows .cell .gone) (.rows .cell
  .cell)))))))) (.rows (.cols (.rows (.rows .cell .cell) .cell) .cell) (.cols .cell .cell))))))], [(4226572, 1048334156, 0), (4226586, 3130525361, 0),
  (4234778, 3120949180, 0), (4238874, 3108208136, 0), (4242970, 957384357, 0), (4247066, 972175245, 0), (4251162, 978194135, 0), (4271642, 991795493,
  0), (4312605, 3175709760, 0), (4472347, 3096931253, 0), (4496923, 988854544, 0), (4550168, 1031223242, 0), (4648475, 1012769399, 0), (4709916,
  3091394856, 0), (4714012, 965445519, 0)]),
  ([(1, .cols (.cols .cell .cell) (.cols (.cols .cell .cell) (.cols (.cols (.rows (.cols .cell .cell) (.cols .cell .cell)) (.rows .cell .cell)) (.cols
  (.rows (.cols (.rows .cell .cell) (.rows (.rows (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell) (.rows .cell .cell)) (.rows .cell .cell))
  (.rows .cell .cell))) (.cols (.rows (.rows .cell .cell) .cell) (.rows .cell .cell))) (.rows (.cols (.rows (.rows .cell (.rows .cell .cell)) (.rows
  (.rows .cell (.rows .cell (.rows (.rows .cell .cell) .cell))) (.rows (.rows .cell .cell) (.rows (.rows .gone (.rows .cell .cell)) (.rows (.rows
  .cell .cell) .cell))))) (.rows .cell (.rows .cell .cell))) (.cols (.rows (.rows (.rows (.rows .cell .cell) .cell) (.rows (.rows .cell (.rows .cell
  .cell)) .cell)) (.rows .cell (.rows .cell .cell))) (.rows (.rows .cell .cell) (.rows (.rows .cell (.rows .cell (.rows .cell .cell))) (.rows (.rows
  (.rows .cell .cell) (.rows (.rows .cell .gone) (.rows .cell .cell))) (.rows (.rows .cell .cell) (.rows (.rows .cell .cell) .cell)))))))))))],
  [(4730396, 986097365, 0), (4750876, 994675129, 0), (4787727, 1047769386, 0), (4943388, 1016091602, 0), (4951581, 3102781995, 0), (4955677,
  961118876, 0), (4963869, 978533259, 0), (4976157, 987900485, 0), (5037598, 3158729104, 0), (5172766, 3137938460, 0), (5201438, 933238054, 0),
  (5205534, 967309814, 0), (5213726, 980542299, 0)])]

theorem run11_27Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 3 33 10 7 8 520319 0 11 7 2048 3583 3615 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (5, 0), (6, 0), (6, 1), (7, 1), (7, 2), (7, 3)] [(5, 1)] run11_27Hard run11_27Cuts 8 10 = true := by decide +kernel

theorem run11_27Table : hardAll true 75 0 run11_27Hard = true := by decide +kernel

theorem run11_27Codes : codes true 75 0 run11_27Cuts = true := by decide +kernel

def run11_28Hard : List Nat := []

def run11_28Cuts : Marks := [([(1, .cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell (.cols .cell (.rows .cell .cell))) (.cols (.cols (.rows (.cols (.rows .cell .cell)
  .cell) .cell) (.rows (.cols .cell (.rows .cell .cell)) .cell)) (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) (.rows (.cols (.rows (.rows
  .cell .cell) (.rows .cell .cell)) (.rows (.rows (.rows .cell .cell) (.rows (.rows .cell .cell) .cell)) (.rows (.rows .cell (.rows .cell (.rows .cell
  .cell))) .cell))) (.cols .cell (.rows .cell .cell)))))))], [(5471774, 1017216343, 0), (5520904, 1054024549, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols .cell (.rows (.cols .cell (.rows .cell .cell)) .cell)))))], [(5852679, 1055383161, 0), (6213133,
  1052782717, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols (.cols .cell (.rows .cell .cell)) (.cols .cell (.cols (.rows .cell .cell) .cell)))))], [(6467084, 1053939810,
  0), (6753794, 1058606652, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell (.cols (.rows .cell .cell) .cell))) (.cols (.cols .cell .cell) (.cols .cell .cell)))], [(6905367, 1048277540,
  0), (6999576, 1047482260, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.rows .cell .cell))))))], [(7654942, 1042936529, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell (.cols .cell (.cols (.rows .cell (.rows (.rows .cell (.rows .cell .cell)) .cell)) .cell)))) (.cols .cell (.cols
  (.cols .cell (.cols (.rows .cell .cell) (.rows (.rows (.rows .cell .cell) .cell) .cell))) .cell)))], [(7966235, 1047919800, 0), (8015390,
  1044427378, 0)])]

theorem run11_28Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 4 33 10 7 8 520319 0 11 7 2048 3583 3615 [(1, 0), (2, 0), (3, 0), (4,
  0), (5, 0), (6, 0), (6, 1), (7, 0), (7, 1), (7, 2), (7, 3), (7, 4)] [(5, 1)] run11_28Hard run11_28Cuts 10 16 = true := by decide +kernel

theorem run11_28Table : hardAll true 75 0 run11_28Hard = true := by decide +kernel

theorem run11_28Codes : codes true 75 0 run11_28Cuts = true := by decide +kernel

def run11_29Hard : List Nat := [5705248, 6250018, 6254114]

def run11_29Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.rows .cell (.cols (.rows .cell (.rows (.rows (.rows .cell .cell) .cell) .cell)) .cell)) .cell) (.cols .cell (.rows
  .cell .cell))) (.cols .cell (.cols .cell .cell))) (.cols .cell .cell))], [(4300329, 3196936053, 0), (4427299, 3189471305, 0), (4550183, 3193925726,
  0), (4668962, 3186242756, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.rows (.cols .cell .cell) (.cols (.rows .cell (.rows .cell (.rows .cell (.rows .cell .cell)))) .cell)) .cell) (.cols
  .cell (.rows .cell (.cols .cell .cell)))) (.cols (.cols .cell (.rows .cell (.cols .cell .cell))) .cell)) (.cols .cell .cell))], [(5099058,
  3200821397, 0), (5156384, 3173339335, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.rows (.cols (.rows (.rows .cell .cell) (.rows (.rows .cell .cell) (.rows (.rows (.rows .cell (.rows .cell .gone))
  (.rows (.rows .cell .cell) (.rows .cell .cell))) (.rows (.rows .cell .cell) .cell)))) .cell) (.cols (.rows (.rows (.rows .cell .cell) (.rows (.rows
  (.rows .cell .cell) .cell) .cell)) (.rows .cell .cell)) (.rows (.rows .cell (.rows .cell .cell)) (.rows (.rows .cell (.rows .cell .cell)) (.rows
  (.rows (.rows .cell .gone) (.rows (.rows .cell .cell) .cell)) (.rows .cell .cell)))))) (.rows (.cols .cell (.rows (.rows .cell .cell) .cell)) (.cols
  (.rows .cell .cell) .cell))) (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell)) (.cols .cell (.cols (.cols .cell (.cols .cell .cell))
  .cell)))], [(5393951, 3146808655, 0), (5434914, 3177903627, 0), (5443103, 3126778091, 0), (5455391, 941518300, 0), (5463583, 975500293, 0),
  (5631520, 3149984278, 0), (5713440, 3095674433, 0), (5717536, 963533429, 0), (5721632, 973582170, 0), (5725728, 978567792, 0), (5766688, 997380805,
  0)]),
  ([(1, .cols (.cols (.cols (.cols (.rows (.cols .cell (.rows (.rows (.rows .cell .cell) .cell) .cell)) (.cols .cell (.rows (.rows .cell .cell) .cell)))
  (.rows (.cols (.rows (.rows .cell (.rows .cell .cell)) (.rows (.rows .cell (.rows .cell .cell)) (.rows (.rows (.rows .cell (.rows .cell .gone))
  (.rows (.rows .cell .cell) .cell)) (.rows (.rows .cell .cell) .cell)))) .cell) (.cols (.rows (.rows (.rows .cell (.rows .cell .cell)) .cell) (.rows
  .cell (.rows .cell .cell))) (.rows (.rows .cell (.rows .cell .cell)) (.rows (.rows .cell (.rows .cell .cell)) (.rows (.rows (.rows .cell .cell)
  (.rows (.rows .cell .gone) (.rows .gone .cell))) (.rows (.rows (.rows .cell .cell) .cell) (.rows .cell .cell)))))))) (.cols (.cols .cell .cell)
  (.cols (.rows .cell .cell) .cell))) (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell))) (.cols (.cols (.cols (.cols (.rows .cell .cell)
  .cell) .cell) .cell) (.cols .cell (.cols (.cols .cell .cell) .cell))))], [(5848616, 3188795638, 0), (5881381, 3181923398, 0), (5971489, 3122011962,
  0), (5979681, 3055814196, 0), (6032929, 997341844, 0), (6110764, 3192770218, 0), (6176289, 1012832558, 0), (6217256, 3186489695, 0), (6225442,
  3135678758, 0), (6229538, 3133271861, 0), (6233637, 3178019402, 0), (6237727, 1029785969, 0), (6237730, 3127969395, 0), (6241826, 3123159644, 0),
  (6241828, 3172784687, 0)])]

theorem run11_29Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 3 33 10 7 8 520319 0 11 7 2048 3615 3647 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (5, 0), (6, 0), (6, 1), (7, 0), (7, 1), (7, 2), (7, 3)] [(5, 1)] run11_29Hard run11_29Cuts 8 12 = true := by decide +kernel

theorem run11_29Table : hardAll true 75 0 run11_29Hard = true := by decide +kernel

theorem run11_29Codes : codes true 75 0 run11_29Cuts = true := by decide +kernel

def run11_30Hard : List Nat := []

def run11_30Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.cols .cell (.rows (.rows .cell .cell) .cell)) (.cols (.rows (.rows (.rows .cell .cell) (.rows (.rows (.rows .cell
  (.rows .cell .cell)) .cell) .cell)) .cell) (.rows (.rows (.rows (.rows (.rows .cell .cell) (.rows .cell .cell)) (.rows .cell .cell)) (.rows (.rows
  .cell (.rows .cell .cell)) .cell)) (.rows .cell .cell)))) (.cols (.cols (.rows (.rows .cell (.rows .cell (.rows (.rows (.rows .cell (.rows .cell
  .cell)) .cell) (.rows (.rows (.rows .cell .gone) (.rows .cell .cell)) (.rows (.rows .cell .cell) .cell))))) (.rows (.rows (.rows (.rows (.rows .cell
  .cell) .cell) .cell) (.rows (.rows .cell (.rows .cell (.rows .cell .cell))) .cell)) (.rows .cell (.rows (.rows (.rows .cell .cell) .cell) .cell))))
  (.rows .cell (.rows .cell (.rows .cell (.rows .cell (.rows (.rows .cell (.rows .cell .cell)) (.rows (.rows .cell .cell) .gone))))))) (.cols .cell
  .cell))) (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell .cell)))) (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols
  .cell (.cols .cell (.cols .cell .cell)))))], [(6299170, 995519493, 0), (6430243, 3151587282, 0), (6487613, 3204770915, 0), (6528547, 3083311852, 0),
  (6569526, 3200058377, 0), (6630948, 3158665052, 0), (6807076, 3117246916, 0), (6811172, 3103801906, 0), (6815268, 958020519, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols (.rows .cell .cell) .cell) (.cols (.rows .cell .cell) (.rows (.rows .cell .cell) .cell))) (.cols (.cols (.rows
  (.rows .cell .cell) .cell) (.rows (.rows (.rows (.rows (.rows (.rows (.rows .cell .cell) (.rows .cell .cell)) (.rows .cell .cell)) (.rows .cell
  .cell)) (.rows .cell .cell)) (.rows (.rows (.rows .cell .cell) .cell) .cell)) (.rows (.rows (.rows .cell .cell) .cell) .cell))) (.cols (.rows (.rows
  .cell (.rows .cell (.rows .cell (.rows (.rows .cell .cell) .cell)))) (.rows (.rows (.rows (.rows .cell (.rows (.rows .cell .gone) (.rows .gone
  .cell))) (.rows (.rows (.rows .cell .cell) .cell) (.rows .cell .cell))) (.rows (.rows .cell .cell) .cell)) (.rows (.rows .cell (.rows .cell .cell))
  (.rows .cell .cell)))) (.rows .cell (.rows .cell (.rows .cell (.rows .cell .cell))))))) (.cols (.cols (.cols .cell (.rows (.rows .cell .cell)
  .cell)) (.cols .cell (.rows .cell .cell))) (.cols .cell (.cols .cell .cell)))) (.cols (.cols .cell .cell) (.cols .cell .cell)))], [(7003684,
  1011625224, 0), (7011872, 1035221785, 0), (7101989, 3102607062, 0), (7106085, 958278940, 0), (7122469, 983451257, 0), (7134757, 990054213, 0),
  (7212581, 1004887050, 0)])]

theorem run11_30Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 2 33 10 7 8 520319 0 11 7 2048 3615 3647 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (5, 0), (6, 0), (7, 0), (7, 1), (7, 2)] [(5, 1)] run11_30Hard run11_30Cuts 12 14 = true := by decide +kernel

theorem run11_30Table : hardAll true 75 0 run11_30Hard = true := by decide +kernel

theorem run11_30Codes : codes true 75 0 run11_30Cuts = true := by decide +kernel

def run11_31Hard : List Nat := [8326697]

def run11_31Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.cols .cell (.rows .cell (.rows (.rows (.rows .cell .cell) .cell) .cell))) (.cols (.rows .cell .cell) (.rows .cell
  .cell))) (.cols (.cols .cell (.rows .cell .cell)) (.cols (.rows (.rows .cell (.rows .cell (.rows .cell .cell))) (.rows .cell .cell)) (.rows (.rows
  (.rows (.rows (.rows (.rows .cell .cell) (.rows .cell .cell)) (.rows .cell (.rows .cell (.rows .gone .cell)))) (.rows (.rows (.rows (.rows .cell
  .cell) .cell) (.rows .cell .cell)) .cell)) (.rows (.rows .cell .cell) .cell)) (.rows (.rows .cell .cell) .cell))))) (.cols (.cols (.cols (.rows
  .cell (.rows (.rows .cell (.rows (.rows .cell (.rows .cell .cell)) (.rows (.rows .gone (.rows .cell .cell)) (.rows .cell .cell)))) (.rows (.rows
  (.rows (.rows .cell .cell) .cell) (.rows .cell .cell)) (.rows .cell .cell)))) (.rows .cell (.rows .cell (.rows .cell (.rows .cell .cell))))) (.cols
  (.rows .cell (.rows .cell (.rows .cell .cell))) (.rows .cell .cell))) (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols (.cols .cell .cell)
  .cell)))], [(7372326, 3136297686, 0), (7396902, 3113198593, 0), (7400998, 3077852605, 0), (7462438, 998082441, 0), (7499301, 1020166605, 0),
  (7540261, 1021548732, 0), (7695911, 3122578162, 0), (7704103, 3100272248, 0), (7708199, 958766838, 0), (7712295, 970469348, 0), (7716391, 976143311,
  0), (7736871, 989720328, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell (.cols (.rows (.rows (.rows .cell (.rows .cell .cell)) .cell) .cell) .cell)) (.cols (.cols (.rows .cell .cell)
  .cell) (.cols (.rows .cell .cell) (.rows (.rows .cell .cell) .cell)))) (.cols (.cols (.cols (.rows (.rows (.rows .cell .cell) .cell) (.rows (.rows
  .cell (.rows .cell (.rows (.rows .cell .cell) .cell))) .cell)) (.rows (.rows (.rows .cell .cell) (.rows (.rows (.rows (.rows (.rows .cell .cell)
  .cell) (.rows .gone (.rows .cell .cell))) (.rows (.rows (.rows .cell .cell) .cell) (.rows .cell .cell))) (.rows (.rows .cell .cell) .cell))) (.rows
  (.rows .cell (.rows .cell .cell)) .cell))) (.cols (.rows .cell (.rows .cell (.rows (.rows .cell (.rows .cell (.rows .cell (.rows .cell .cell))))
  (.rows (.rows (.rows .cell .gone) (.rows (.rows .cell .cell) .cell)) (.rows (.rows .cell .cell) .cell))))) (.rows .cell (.rows .cell (.rows .cell
  .cell))))) (.cols (.cols .cell (.rows .cell (.rows .cell .cell))) .cell))) (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)))],
  [(7876134, 1022540161, 0), (7896616, 3153182768, 0), (7913010, 3192868530, 0), (8003112, 3126953890, 0), (8007208, 3122662017, 0), (8015400,
  3102271109, 0), (8019496, 957435653, 0), (8023592, 969637961, 0), (8027688, 975644762, 0), (8048168, 989264230, 0), (8072752, 3189539084, 0),
  (8310313, 3133825451, 0), (8330793, 3114729348, 0), (8334889, 3097123079, 0), (8338985, 959682023, 0), (8359465, 985058841, 0)])]

theorem run11_31Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 2 33 10 7 8 520319 0 11 7 2048 3615 3647 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (5, 0), (6, 0), (7, 0), (7, 1), (7, 2)] [(5, 1)] run11_31Hard run11_31Cuts 14 16 = true := by decide +kernel

theorem run11_31Table : hardAll true 75 0 run11_31Hard = true := by decide +kernel

theorem run11_31Codes : codes true 75 0 run11_31Cuts = true := by decide +kernel

def run11_32Hard : List Nat := [5734035]

def run11_32Cuts : Marks := [([(10, .cols .cell .cell), (11, .cols .cell .cell)], [(4451994, 3225846869, 8), (4587075, 3209201047, 10)]),
  ([(3, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell), (7, .cols .cell .cell), (8, .cols .cell (.cols (.cols .cell (.cols .cell (.cols
  (.rows .cell (.rows .cell .cell)) .cell))) .cell)), (9, .cols .cell .cell), (10, .cols (.cols .cell .cell) .cell), (11, .cols .cell .cell)],
  [(4890184, 3210637499, 10)]),
  ([(8, .cols .cell .cell), (10, .cols .cell (.cols .cell .cell)), (11, .cols .cell (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell))],
  []),
  ([(9, .cols (.cols (.cols .cell .cell) .cell) .cell), (10, .cols .cell .cell), (11, .cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell)))],
  [(5828355, 3237653889, 2), (5910121, 3217675259, 9)]),
  ([(10, .cols .cell .cell), (11, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell)], [(6393518, 3228164272, 7)]),
  ([(8, .cols .cell .cell), (9, .cols (.cols (.cols .cell .cell) .cell) .cell), (10, .cols (.cols .cell .cell) .cell), (11, .cols .cell .cell)], []),
  ([(7, .cols .cell .cell), (8, .cols .cell .cell), (10, .cols .cell .cell), (11, .cols (.cols .cell .cell) (.cols .cell .cell))], [(7482967,
  3213100645, 10), (7536391, 3237968197, 2)]),
  ([(8, .cols .cell .cell), (10, .cols (.cols .cell .cell) .cell), (11, .cols (.cols .cell .cell) (.cols .cell (.cols .cell (.cols .cell .cell))))],
  [(7937649, 3218310664, 9), (7945869, 3223111561, 8)])]

theorem run11_32Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 5 33 10 7 8 520319 0 11 7 2048 3647 3887 [(5, 0), (6, 0), (7, 0), (7,
  1), (7, 2), (7, 3), (7, 4), (7, 5)] [(5, 4), (4, 7)] run11_32Hard run11_32Cuts 8 16 = true := by decide +kernel

theorem run11_32Table : hardAll true 75 0 run11_32Hard = true := by decide +kernel

theorem run11_32Codes : codes true 75 0 run11_32Cuts = true := by decide +kernel

def run11_33Hard : List Nat := []

def run11_33Cuts : Marks := [([], []),
  ([], [(5124076, 3276058291, 2)]),
  ([], [(5762956, 3252194855, 27)]),
  ([], [(6188871, 3244099515, 34)]),
  ([], [(6344582, 3251260745, 28)]),
  ([(25, .cols .cell .cell)], []),
  ([(33, .cols .cell .cell)], [(7704525, 3264216628, 15), (7737147, 3242569361, 35), (7798664, 3251505621, 27)]),
  ([], [])]

theorem run11_33Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 4 33 10 7 8 520319 0 11 7 2048 3887 4079 [(7, 0), (7, 1), (7, 2), (7,
  3), (7, 4)] [(4, 3), (3, 10), (2, 10), (1, 11), (0, 2)] run11_33Hard run11_33Cuts 8 16 = true := by decide +kernel

theorem run11_33Table : hardAll true 75 0 run11_33Hard = true := by decide +kernel

theorem run11_33Codes : codes true 75 0 run11_33Cuts = true := by decide +kernel

def run11_34Hard : List Nat := []

def run11_34Cuts : Marks := [([], [(4562928, 3279416724, 15)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run11_34Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 0 33 10 7 8 520319 0 11 7 2048 4079 4096 [(7, 0)] [(0, 17)]
  run11_34Hard run11_34Cuts 8 16 = true := by decide +kernel

theorem run11_34Table : hardAll true 75 0 run11_34Hard = true := by decide +kernel

theorem run11_34Codes : codes true 75 0 run11_34Cuts = true := by decide +kernel

end AsIf.Digamma
