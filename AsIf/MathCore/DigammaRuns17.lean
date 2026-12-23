import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run5. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run5_23Hard : List Nat := []

def run5_23Cuts : Marks := [([(4, .cols .cell (.cols .cell .cell))], []),
  ([(9, .cols .cell .cell)], []),
  ([], [(4730802, 1103751583, 10)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(14, .cols .cell .cell)], []),
  ([], []),
  ([(14, .cols .cell .cell)], []),
  ([], []),
  ([], [(7092002, 1102306480, 8)]),
  ([], []),
  ([(13, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([], [])]

theorem run5_23Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 11 33 10 8 4 2048 0 5 0 32 6143 28671 [(0, 8), (0, 9), (0, 10), (0,
  11)] [(9, 4), (10, 8), (11, 6)] run5_23Hard run5_23Cuts 16 32 = true := by decide +kernel

theorem run5_23Table : hardAll true 69 0 run5_23Hard = true := by decide +kernel

theorem run5_23Codes : codes true 69 0 run5_23Cuts = true := by decide +kernel

def run5_24Hard : List Nat := []

def run5_24Cuts : Marks := [([], [(4234319, 1092538401, 10)]),
  ([], []),
  ([], [(4756402, 1093011399, 11)]),
  ([], []),
  ([], []),
  ([], [(5540160, 1093661394, 12)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(6873022, 1090323982, 2)]),
  ([], [(7125139, 1091599961, 6)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(8157844, 1094827860, 14)])]

theorem run5_24Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 11 33 10 8 4 2048 0 5 0 32 28671 61439 [(0, 11)] [(11, 16)] run5_24Hard
  run5_24Cuts 16 32 = true := by decide +kernel

theorem run5_24Table : hardAll true 69 0 run5_24Hard = true := by decide +kernel

theorem run5_24Codes : codes true 69 0 run5_24Cuts = true := by decide +kernel

def run5_25Hard : List Nat := []

def run5_25Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(7, .cols (.cols .cell (.cols .cell .cell)) .cell)], [(5579532, 1087403638, 9), (5598816, 1085258199, 0)]),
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

theorem run5_25Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 11 33 10 8 4 2048 0 5 0 32 61439 94207 [(0, 8), (0, 9), (0, 10), (0,
  11)] [(11, 16)] run5_25Hard run5_25Cuts 16 32 = true := by decide +kernel

theorem run5_25Table : hardAll true 69 0 run5_25Hard = true := by decide +kernel

theorem run5_25Codes : codes true 69 0 run5_25Cuts = true := by decide +kernel

def run5_26Hard : List Nat := []

def run5_26Cuts : Marks := [([], []),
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

theorem run5_26Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 11 33 10 8 4 2048 0 5 0 32 94207 126975 [(0, 11)] [(11, 16)]
  run5_26Hard run5_26Cuts 16 32 = true := by decide +kernel

theorem run5_26Table : hardAll true 69 0 run5_26Hard = true := by decide +kernel

theorem run5_26Codes : codes true 69 0 run5_26Cuts = true := by decide +kernel

def run5_27Hard : List Nat := []

def run5_27Cuts : Marks := [([], []),
  ([], []),
  ([(15, .cols (.cols .cell (.cols .cell .cell)) .cell)], [(4853607, 1081222674, 12)]),
  ([], [(5115706, 1081311202, 12)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(6166030, 1081345489, 11), (6167695, 1081081439, 10)]),
  ([], []),
  ([], [(6696569, 1080495748, 8)]),
  ([], []),
  ([], []),
  ([], [(7477096, 1081649240, 11)]),
  ([], []),
  ([], []),
  ([], [])]

theorem run5_27Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 11 33 10 8 4 2048 0 5 0 32 126975 159743 [(0, 8), (0, 9), (0, 10), (0,
  11)] [(11, 16)] run5_27Hard run5_27Cuts 16 32 = true := by decide +kernel

theorem run5_27Table : hardAll true 69 0 run5_27Hard = true := by decide +kernel

theorem run5_27Codes : codes true 69 0 run5_27Cuts = true := by decide +kernel

def run5_28Hard : List Nat := [7525289]

def run5_28Cuts : Marks := [([], [(4358755, 1076116258, 12)]),
  ([], []),
  ([(7, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell)], [(4908010, 1067821088, 0)]),
  ([], []),
  ([(7, .cols .cell .cell)], [(5413189, 1075320625, 9)]),
  ([], [(5691590, 1069792223, 1)]),
  ([], []),
  ([], [(6204725, 1074504293, 7)]),
  ([], [(6473285, 1072556973, 4)]),
  ([], []),
  ([(13, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([(5, .cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell)], [(7526928, 1070642249, 1), (7529619, 1069225844, 0)]),
  ([], []),
  ([], []),
  ([], [])]

theorem run5_28Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 11 33 10 8 4 2048 0 5 0 32 159743 190463 [(0, 7), (0, 8), (0, 9), (0,
  10), (0, 11)] [(11, 15)] run5_28Hard run5_28Cuts 16 32 = true := by decide +kernel

theorem run5_28Table : hardAll true 69 0 run5_28Hard = true := by decide +kernel

theorem run5_28Codes : codes true 69 0 run5_28Cuts = true := by decide +kernel

def run5_29Hard : List Nat := []

def run5_29Cuts : Marks := [([(1, .cols .cell (.cols (.cols .cell (.cols .cell (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell))) (.cols (.cols (.cols .cell .cell)
  .cell) .cell))), (2, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([(1, .cols .cell .cell), (3, .cols .cell (.cols .cell .cell))], [(4919313, 1055938000, 1), (4922754, 1043099031, 0)]),
  ([(1, .cols .cell .cell)], [(5172336, 1066781354, 6), (5183354, 1051136810, 1), (5184079, 1048978006, 0), (5184844, 1044727379, 0), (5185126,
  1042986424, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell (.cols .cell (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell)))) .cell), (2, .cols (.cols .cell
  (.cols .cell .cell)) .cell)], []),
  ([], []),
  ([], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))], [(6223604, 1065838035, 5), (6230738, 1057016218, 1)]),
  ([(1, .cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))), (3, .cols .cell .cell)], [(6494659, 1052463269, 0)]),
  ([(2, .cols .cell .cell), (4, .cols .cell .cell)], [(6744166, 1068269929, 6), (6758037, 1049280876, 0)]),
  ([], [(7013381, 1063034554, 3), (7014754, 1061226984, 2)]),
  ([(4, .cols (.cols .cell .cell) .cell)], [(7282326, 1050409921, 0)]),
  ([], [(7542832, 1055929213, 0)]),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell)
  .cell))))), (4, .cols .cell .cell)], []),
  ([], [(8055650, 1068536272, 6)]),
  ([], [])]

theorem run5_29Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 11 33 10 8 4 2048 0 5 0 32 190463 204799 [(0, 3), (0, 4), (0, 5), (0,
  6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11)] [(11, 7)] run5_29Hard run5_29Cuts 16 32 = true := by decide +kernel

theorem run5_29Table : hardAll true 69 0 run5_29Hard = true := by decide +kernel

theorem run5_29Codes : codes true 69 0 run5_29Cuts = true := by decide +kernel

def run5_30Hard : List Nat := []

def run5_30Cuts : Marks := [([(1, .cols (.cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))) (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols (.cols
  (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))) .cell) (.cols .cell .cell)) (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols
  (.cols .cell .cell) (.cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell))))) (.cols (.cols (.cols (.cols .gone (.cols .gone .cell)) (.cols
  (.cols .cell .cell) .cell)) (.cols .cell .cell)) (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell)))))) (.cols (.cols (.cols (.cols .cell
  (.cols (.cols .cell .cell) .cell)) (.cols .cell (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell))) .cell) (.cols .cell (.cols .cell
  .cell))))) (.cols (.cols (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell) .cell) (.cols .cell .cell)) (.cols (.cols .cell .cell)
  .cell)))], [(4399692, 1013362674, 0), (4399804, 996115552, 0), (4399830, 980644601, 0), (4399837, 965239949, 0), (4399839, 949022875, 0), (4399840,
  3084749300, 0), (4399841, 3103766299, 0), (4399858, 3135562739, 0), (4399894, 3148482329, 0), (4400201, 3171819093, 0)]),
  ([(1, .cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))) (.cols
  .cell .cell)) (.cols (.cols .cell .cell) (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell .cell) (.cols (.cols (.cols .cell
  .gone) (.cols (.cols .cell .cell) .cell)) (.cols .cell (.cols .cell .cell))))) (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) .cell)
  (.cols .cell .cell)))))) (.cols (.cols (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell (.cols (.cols .cell
  .cell) .cell))) (.cols .cell (.cols .cell .cell))) (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) .cell)) (.cols .cell (.cols
  .cell .cell))))], [(4661915, 1020937789, 0), (4662065, 1011465833, 0), (4662187, 975168650, 0), (4662191, 963408775, 0), (4662193, 940277334, 0),
  (4662194, 3095648023, 0), (4662210, 3134316755, 0), (4662223, 3141198819, 0), (4662256, 3150284822, 0), (4662353, 3162245679, 0), (4663049,
  3182076554, 0)]),
  ([(1, .cols (.cols .cell (.cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell)))) (.cols (.cols (.cols (.cols .cell (.cols .cell (.cols (.cols
  .cell .cell) (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols (.cols .cell .cell) .gone)))))) (.cols (.cols (.cols (.cols (.cols (.cols
  (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell (.cols .cell .cell))) (.cols
  .cell .cell))) (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell))) (.cols (.cols (.cols .cell .cell) .cell) .cell)))], [(4924234,
  1022529566, 0), (4924428, 1010017868, 0), (4924493, 999935406, 0), (4924535, 975599362, 0), (4924541, 946193653, 0), (4924542, 3090145921, 0),
  (4924543, 3104924485, 0), (4924544, 3111571122, 0), (4924558, 3134218261, 0), (4924573, 3142014173, 0), (4924650, 3157006964, 0), (4924671,
  3159195588, 0), (4924746, 3164764324, 0), (4924848, 3170101516, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols (.cols .cell (.cols .cell
  .cell)) (.cols (.cols (.cols (.cols .cell (.cols (.cols .cell .gone) (.cols .gone .cell))) (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell
  .cell))) (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell))) (.cols .cell .cell))) (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell
  .cell)))) (.cols (.cols .cell .cell) .cell)))], [(5186525, 1024363799, 0), (5186537, 1024053693, 0), (5186799, 1007178596, 0), (5186872, 983630035,
  0), (5186875, 980779863, 0), (5186883, 958790852, 0), (5186884, 947903634, 0), (5186885, 3088596246, 0), (5186886, 3104577146, 0), (5186887,
  3111263864, 0), (5186904, 3136758755, 0), (5186938, 3148500587, 0), (5187066, 3163617039, 0)]),
  ([(1, .cols (.cols .cell .cell) (.cols (.cols .cell (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols (.cols
  .cell .cell) (.cols (.cols .cell .cell) .cell)))))) (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell (.cols .cell
  .gone))) (.cols (.cols .gone (.cols .cell .cell)) (.cols .cell .cell))) (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) .cell))
  (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols .cell .cell)) (.cols .cell (.cols (.cols .cell .cell) .cell))) (.cols (.cols .cell .cell)
  (.cols (.cols .cell .cell) .cell)))))], [(5448057, 1038458760, 0), (5449208, 985480341, 0), (5449221, 959712974, 0), (5449222, 949673437, 0),
  (5449223, 3083439600, 0), (5449224, 3103762029, 0), (5449227, 3118063157, 0), (5449242, 3136747203, 0), (5449432, 3165146622, 0), (5449470,
  3167157282, 0)])]

theorem run5_30Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 9 33 10 8 4 2048 0 5 0 32 204799 206847 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9)] [(11, 1)] run5_30Hard run5_30Cuts 16 21 = true := by decide +kernel

theorem run5_30Table : hardAll true 69 0 run5_30Hard = true := by decide +kernel

theorem run5_30Codes : codes true 69 0 run5_30Cuts = true := by decide +kernel

def run5_31Hard : List Nat := [5973887]

def run5_31Cuts : Marks := [([(1, .cols .cell (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols
  .cell (.cols .cell (.cols .cell .cell)))) (.cols (.cols (.cols (.cols (.cols .cell .cell) (.cols .gone (.cols .gone .cell))) (.cols (.cols (.cols
  .cell .cell) .cell) .cell)) (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell))))) (.cols (.cols (.cols
  (.cols .cell .cell) .cell) (.cols .cell .cell)) (.cols .cell .cell)))))], [(5711528, 993368927, 0), (5711550, 975110042, 0), (5711555, 955244444,
  0), (5711556, 931510818, 0), (5711557, 3098346536, 0), (5711558, 3107830843, 0), (5711596, 3145766301, 0)]),
  ([(1, .cols (.cols .cell .cell) (.cols .cell (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell (.cols (.cols .cell (.cols
  .cell (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell .cell) (.cols
  (.cols .cell .gone) .gone)))))) (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)) (.cols .cell .cell))
  (.cols .cell .cell)) (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell)) (.cols .cell (.cols .cell .cell)))))))], [(5971989, 1044042260,
  0), (5972526, 1040644658, 0), (5972903, 1036266439, 0), (5973847, 997636338, 0), (5973873, 983323347, 0), (5973877, 978378407, 0), (5973880,
  973276999, 0), (5973882, 966673070, 0), (5973884, 953799861, 0), (5973885, 916681777, 0), (5973886, 3099944912, 0), (5973898, 3131577788, 0),
  (5973899, 3132428543, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols (.cols .cell .cell) (.cols .cell (.cols .cell (.cols .cell .cell))))))], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], [(6759751, 1037959190, 0)]),
  ([(1, .cols .cell (.cols (.cols .cell .cell) .cell))], []),
  ([(1, .cols .cell (.cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))))) .cell))], [(7283813,
  1042808271, 0)]),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([], [(7808638, 1041486793, 0)]),
  ([(1, .cols .cell (.cols .cell .cell))], [(8069968, 1047856673, 0)]),
  ([], [(8332570, 1045942120, 0)])]

theorem run5_31Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 11 33 10 8 4 2048 0 5 0 32 204799 206847 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11)] [(11, 1)] run5_31Hard run5_31Cuts 21 32 = true := by decide +kernel

theorem run5_31Table : hardAll true 69 0 run5_31Hard = true := by decide +kernel

theorem run5_31Codes : codes true 69 0 run5_31Cuts = true := by decide +kernel

def run5_32Hard : List Nat := []

def run5_32Cuts : Marks := [([(1, .cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell)))], []),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell)) .cell)], []),
  ([(1, .cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell)], []),
  ([(1, .cols (.cols (.cols .cell .cell) .cell) .cell)], []),
  ([(1, .cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell .cell)))], []),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell))], [(5711984, 3173885207,
  0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols .cell .cell)) (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell)
  .cell))], [(5974098, 3165472079, 0), (5974431, 3177136514, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell (.cols (.cols .cell .cell) (.cols
  .cell (.cols .cell .cell)))) (.cols (.cols (.cols .cell .gone) (.cols (.cols .cell .cell) .cell)) (.cols (.cols (.cols .cell .cell) .cell) .cell))))
  (.cols (.cols (.cols .cell .cell) (.cols .cell (.cols .cell (.cols .cell .cell)))) (.cols (.cols (.cols .cell .cell) .cell) .cell))) (.cols (.cols
  .cell .cell) (.cols .cell .cell))) (.cols .cell .cell)) (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell)) (.cols .cell .cell))],
  [(6236209, 947672963, 0), (6236210, 3089446162, 0), (6236453, 3167174179, 0), (6236602, 3173055065, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols (.cols .cell .cell) (.cols
  .cell (.cols (.cols .cell .cell) .cell))) (.cols (.cols (.cols (.cols (.cols .cell .cell) .gone) (.cols (.cols .gone .cell) .cell)) (.cols (.cols
  (.cols .cell .cell) .cell) (.cols .cell .cell))) (.cols .cell .cell))))) (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell
  .cell)) (.cols .cell .cell))) (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols (.cols .cell .cell) .cell)))) (.cols (.cols .cell .cell)
  (.cols .cell .cell)))], [(6498529, 953341332, 0), (6498530, 887867473, 0), (6498531, 3100704684, 0), (6498610, 3154336353, 0), (6499517, 3184359778,
  0)]),
  ([(1, .cols (.cols (.cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))))) (.cols (.cols .cell (.cols .cell
  (.cols .cell (.cols .cell (.cols .cell .cell))))) (.cols (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols .cell (.cols
  .cell .gone)))) (.cols (.cols (.cols (.cols .gone .cell) (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell .cell) .cell)))
  (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell)))) (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols (.cols .cell .cell) .cell) .cell)))
  (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell)))], [(6760548, 1022681231, 0), (6760846, 942647730, 0),
  (6760847, 3094768774, 0), (6760920, 3153259618, 0), (6760992, 3161494542, 0)]),
  ([(1, .cols (.cols (.cols .cell (.cols .cell (.cols (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell)) (.cols .cell (.cols .cell (.cols
  .cell .cell)))))) (.cols (.cols (.cols (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell (.cols .cell (.cols .cell .gone)))
  (.cols (.cols .gone (.cols .cell .cell)) (.cols .cell .cell))))) (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols .cell .cell))
  (.cols (.cols .cell .cell) .cell))) (.cols (.cols .cell .cell) (.cols .cell .cell))) (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) .cell)))
  (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)))], [(7022808, 1024501376, 0), (7023057, 1009306026, 0), (7023121, 997966842, 0),
  (7023147, 983501912, 0), (7023148, 982633238, 0), (7023157, 961796115, 0), (7023158, 953387801, 0), (7023159, 3030098840, 0), (7023160, 3100951570,
  0), (7023455, 3170267559, 0)])]

theorem run5_32Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 10 33 10 8 4 2048 0 5 0 32 206847 208895 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10)] [(11, 1)] run5_32Hard run5_32Cuts 16 27 = true := by decide +kernel

theorem run5_32Table : hardAll true 69 0 run5_32Hard = true := by decide +kernel

theorem run5_32Codes : codes true 69 0 run5_32Cuts = true := by decide +kernel

def run5_33Hard : List Nat := []

def run5_33Cuts : Marks := [([(1, .cols (.cols .cell (.cols (.cols .cell (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols (.cols .cell (.cols (.cols .cell (.cols
  (.cols .cell .cell) .cell)) (.cols .cell (.cols .gone (.cols .gone .cell))))) (.cols (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell .cell))
  .cell) (.cols .cell .cell)) (.cols .cell .cell))))) (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols .cell .cell)) (.cols
  (.cols .cell .cell) (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)))) (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell))))
  (.cols (.cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell))) (.cols .cell (.cols .cell .cell))))], [(7285057, 1026165939, 0), (7285274,
  1017186238, 0), (7285466, 961160611, 0), (7285467, 952044821, 0), (7285468, 3073480318, 0), (7285469, 3102438506, 0), (7285472, 3118125278, 0),
  (7285531, 3151133073, 0), (7285560, 3155798916, 0)]),
  ([(1, .cols (.cols .cell (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell
  (.cols .cell .cell)) (.cols .cell (.cols .cell (.cols .cell (.cols .cell .gone)))))) (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell)
  .cell) (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell .cell)))))
  (.cols (.cols (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell)) (.cols .cell .cell)) (.cols (.cols .cell
  .cell) .cell)))], [(7546982, 1034131252, 0), (7547772, 956712954, 0), (7547773, 936963289, 0), (7547774, 3097500482, 0), (7547776, 3113431896, 0),
  (7547811, 3145530044, 0), (7547942, 3163400385, 0), (7548881, 3186359397, 0)]),
  ([(1, .cols (.cols (.cols .cell (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)))) (.cols (.cols .cell (.cols .cell .cell))
  (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols .cell (.cols .cell .cell))))))))
  (.cols (.cols (.cols (.cols (.cols (.cols .cell (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols (.cols .cell .cell) (.cols .gone
  (.cols .cell .cell))))) (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell .cell)
  .cell))) (.cols (.cols .cell .cell) (.cols .cell .cell))) (.cols (.cols (.cols .cell .cell) (.cols .cell (.cols (.cols .cell .cell) .cell))) (.cols
  .cell .cell))) (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell)))], [(7809479, 1031307208, 0), (7810065, 982077874, 0), (7810075, 934122108,
  0), (7810076, 3098280958, 0), (7810097, 3138570583, 0)]),
  ([(1, .cols (.cols .cell .cell) (.cols (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell))) (.cols
  (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell (.cols .cell .gone)) (.cols (.cols (.cols .gone .cell)
  .cell) (.cols (.cols .cell .cell) .cell))))) (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) .cell)) (.cols .cell
  .cell)))) (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols (.cols .cell
  (.cols .cell .cell)) .cell))))], [(8072277, 1008963663, 0), (8072335, 998465701, 0), (8072357, 988029541, 0), (8072373, 951824949, 0), (8072374,
  3076923314, 0), (8072375, 3103079394, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell (.cols .cell .cell))) (.cols (.cols (.cols .cell (.cols (.cols .cell
  .cell) .cell)) (.cols (.cols (.cols .cell .cell) (.cols (.cols (.cols .cell (.cols (.cols .cell .cell) (.cols .cell .gone))) (.cols (.cols (.cols
  (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell))) (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell)))
  (.cols (.cols .cell .cell) .cell))) (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) .cell)))], [(8334575, 1008738026, 0), (8334597,
  1005956003, 0), (8334655, 985877523, 0), (8334669, 941666150, 0), (8334670, 3095997138, 0)])]

theorem run5_33Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 9 33 10 8 4 2048 0 5 0 32 206847 208895 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9)] [(11, 1)] run5_33Hard run5_33Cuts 27 32 = true := by decide +kernel

theorem run5_33Table : hardAll true 69 0 run5_33Hard = true := by decide +kernel

theorem run5_33Codes : codes true 69 0 run5_33Cuts = true := by decide +kernel

end AsIf.Digamma
