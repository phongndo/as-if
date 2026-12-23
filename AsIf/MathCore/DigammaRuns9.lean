import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run2, run3. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run2_25Hard : List Nat := [5616772, 5617050, 5617114]

def run2_25Cuts : Marks := [([], [(1425276, 3199154900, 1)]),
  ([], [(3523600, 3190947400, 0), (3525519, 3191789831, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell) (.cols .cell
  .cell))), (2, .cols (.cols (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell) (.cols .cell (.cols (.cols .cell (.cols (.cols .cell
  (.cols .cell .cell)) .cell)) (.cols (.cols .cell .cell) .cell)))) (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols (.cols .cell
  .cell) .cell) .cell)) (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) (.cols (.cols .cell (.cols (.cols .cell .cell)
  .cell)) (.cols .cell (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell)))) (.cols (.cols (.cols (.cols .cell (.cols (.cols .cell .cell)
  .cell)) (.cols (.cols (.cols .cell .gone) .gone) .gone)) (.cols (.cols (.cols .gone (.cols (.cols .gone .cell) .cell)) (.cols .cell (.cols .cell
  (.cols .cell .cell)))) (.cols (.cols (.cols .cell .cell) .cell) .cell))) (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)) (.cols
  (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell .cell)))))) (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols (.cols
  .cell .cell) .cell) .cell)) (.cols .cell (.cols .cell .cell))) (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell (.cols .cell
  (.cols .cell (.cols .cell .cell))))))))) (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) .cell) .cell)
  (.cols .cell (.cols .cell .cell))) (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell)
  .cell) .cell) .cell)))))], [(5616390, 999055708, 1), (5616440, 998359263, 1), (5616527, 996050231, 1), (5616661, 992316018, 1), (5616968, 973850126,
  1), (5616997, 968151747, 1), (5616998, 967928639, 1), (5617018, 962242820, 1), (5617022, 960457872, 1), (5617025, 959119153, 1), (5617035,
  953012083, 1), (5617038, 950334577, 1), (5617041, 947401409, 1), (5617042, 945616388, 1), (5617043, 943831363, 1), (5617044, 942046336, 1),
  (5617045, 940261304, 1), (5617046, 937428444, 1), (5617047, 933858368, 1), (5617048, 929441083, 1), (5617049, 921854928, 1), (5617051, 3066128844,
  1), (5617052, 3075319906, 1), (5617053, 3080539637, 1), (5617054, 3084109761, 1), (5617055, 3087343817, 1), (5617056, 3089128886, 1), (5617057,
  3090913958, 1), (5617058, 3092699033, 1), (5617059, 3094484111, 1), (5617061, 3096725315, 1), (5617072, 3105164179, 1), (5617080, 3108734454, 1),
  (5617085, 3110965905, 1), (5617087, 3111858490, 1), (5617117, 3118710628, 1), (5617141, 3122314378, 1), (5617142, 3122425964, 1), (5617164,
  3124880888, 1), (5617269, 3132774884, 1), (5617365, 3137736072, 1), (5617389, 3138405883, 1), (5617405, 3138852439, 1), (5617604, 3144407628, 1),
  (5617790, 3147664910, 1), (5617963, 3150081313, 1), (5618114, 3152191080, 1), (5619079, 3159902503, 1), (5620326, 3165573503, 0), (5620863,
  3167458441, 0)]),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols .cell .cell)], [(7713016, 1041055691, 1), (7713291, 1040935934, 1), (7716872, 1038554123, 0),
  (7717081, 1038370762, 0)])]

theorem run2_25Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 12 33 10 14 5 4096 9 3 0 4 1421311 1429503 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12)] [(12, 2)] run2_25Hard run2_25Cuts 0 4 = true := by decide +kernel

theorem run2_25Table : hardAll true 66 0 run2_25Hard = true := by decide +kernel

theorem run2_25Codes : codes true 66 0 run2_25Cuts = true := by decide +kernel

def run2_26Hard : List Nat := []

def run2_26Cuts : Marks := [([], []),
  ([], []),
  ([(2, .cols (.cols .cell .cell) .cell), (3, .cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell)))], [(5625178, 3176784843, 2), (5625491,
  3177339247, 2), (5631969, 3184086433, 1), (5635183, 3186979670, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols .cell .cell)) (.cols (.cols (.cols .cell (.cols (.cols .cell (.cols .cell
  (.cols .cell .cell))) .cell)) (.cols .cell .cell)) (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols (.cols (.cols .cell .cell)
  .cell) .cell) .cell)))), (2, .cols (.cols .cell .cell) .cell), (3, .cols .cell .cell)], [(7728911, 1023940970, 1), (7729340, 1022930115, 0),
  (7729441, 1022566971, 0), (7732071, 1011148369, 0), (7732345, 1009166887, 0), (7732701, 1006548590, 0), (7732754, 1005781229, 0)])]

theorem run2_26Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 12 33 10 14 5 4096 9 3 0 4 1429503 1441791 [(0, 4), (0, 5), (0, 6), (0,
  7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12)] [(12, 3)] run2_26Hard run2_26Cuts 0 4 = true := by decide +kernel

theorem run2_26Table : hardAll true 66 0 run2_26Hard = true := by decide +kernel

theorem run2_26Codes : codes true 66 0 run2_26Cuts = true := by decide +kernel

def run2_27Hard : List Nat := []

def run2_27Cuts : Marks := [([], [(1446235, 3203821734, 0), (1448757, 3204396729, 0)]),
  ([(2, .cols .cell .cell)], []),
  ([(2, .cols (.cols .cell .cell) .cell)], [(5644006, 3191345408, 0)]),
  ([(1, .cols (.cols .cell (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell)), (2, .cols
  (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell)) (.cols
  .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)))) (.cols (.cols (.cols (.cols (.cols .cell (.cols (.cols .cell (.cols .cell (.cols .cell
  .cell))) .cell)) (.cols .cell (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell))))) (.cols (.cols (.cols (.cols (.cols .cell
  .cell) .cell) (.cols .cell (.cols (.cols .cell .cell) .cell))) (.cols (.cols (.cols .cell .cell) (.cols (.cols .cell .gone) .gone)) .gone)) (.cols
  (.cols (.cols .gone (.cols .gone (.cols .gone .cell))) (.cols (.cols .cell .cell) .cell)) (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell)
  .cell)))) (.cols (.cols (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell .cell)) (.cols
  (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell) (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols .cell (.cols (.cols .cell
  .cell) .cell))))) (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols (.cols (.cols .cell .cell) .cell) .cell)))) (.cols (.cols (.cols
  .cell (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell (.cols .cell .cell))
  (.cols (.cols (.cols .cell .cell) .cell) .cell)))) (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols (.cols .cell .cell) .cell) .cell)))],
  [(7733277, 998164782, 1), (7733386, 995004617, 1), (7733567, 989655187, 1), (7733575, 989191084, 1), (7733678, 983215101, 1), (7733685, 982808920,
  1), (7733705, 981648374, 1), (7733737, 978115670, 1), (7733743, 977419280, 1), (7733764, 974981845, 1), (7733770, 974285415, 1), (7733824,
  961221720, 1), (7733825, 960757380, 1), (7733826, 960293039, 1), (7733833, 957042625, 1), (7733840, 951283021, 1), (7733841, 950354311, 1),
  (7733842, 949425599, 1), (7733843, 948496885, 1), (7733844, 947223634, 1), (7733845, 945366198, 1), (7733846, 943508759, 1), (7733847, 941651317,
  1), (7733848, 939793870, 1), (7733849, 936348743, 1), (7733850, 932633835, 1), (7733851, 926702351, 1), (7733852, 915798130, 1), (7733853,
  3055127218, 1), (7733854, 3071787425, 1), (7733855, 3078918226, 1), (7733856, 3082633179, 1), (7733857, 3086348140, 1), (7733858, 3088535426, 1),
  (7733859, 3090392914, 1), (7733860, 3092250406, 1), (7733861, 3094107901, 1), (7733866, 3099395893, 1), (7733867, 3100324652, 1), (7733870,
  3103110941, 1), (7733871, 3103912334, 1), (7733892, 3112919083, 1), (7733919, 3119188701, 1), (7733924, 3120349779, 1), (7733976, 3126493931, 1),
  (7733983, 3127306782, 1), (7733994, 3128584141, 1), (7734038, 3131322322, 1), (7734382, 3144321963, 1), (7734619, 3148468713, 1), (7734939,
  3153121103, 1), (7735231, 3155742829, 1), (7736419, 3163451217, 1), (7737734, 3168253248, 0), (7737818, 3168560434, 0), (7738867, 3171647438, 0),
  (7739687, 3173151424, 0), (7740531, 3174702087, 0)])]

theorem run2_27Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 12 33 10 14 5 4096 9 3 0 4 1441791 1449983 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12)] [(12, 2)] run2_27Hard run2_27Cuts 0 4 = true := by decide +kernel

theorem run2_27Table : hardAll true 66 0 run2_27Hard = true := by decide +kernel

theorem run2_27Codes : codes true 66 0 run2_27Cuts = true := by decide +kernel

def run2_28Hard : List Nat := []

def run2_28Cuts : Marks := [([(13, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(1469542, 3206851268, 8), (1470677, 3206987078, 7), (1474253, 3207417227, 7)]),
  ([(7, .cols (.cols (.cols .cell .cell) .cell) .cell), (8, .cols .cell .cell)], [(3547513, 3198868550, 12), (3562130, 3202280661, 9), (3570423,
  3204265116, 7), (3572393, 3204595090, 6), (3582579, 3205844929, 4), (3584361, 3206066614, 3)]),
  ([(2, .cols .cell .cell), (3, .cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))], [(5651116, 3194638825, 11), (5651896, 3195003141, 11),
  (5668501, 3199483059, 7), (5669335, 3199685376, 6)]),
  ([(6, .cols (.cols .cell .cell) .cell), (7, .cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))), (10, .cols (.cols .cell .cell) .cell), (11,
  .cols (.cols .cell .cell) .cell), (12, .cols .cell .cell), (13, .cols (.cols .cell (.cols .cell (.cols (.cols (.cols (.cols .cell (.cols .cell
  (.cols .cell .cell))) .cell) .cell) .cell))) (.cols (.cols (.cols .cell .cell) .cell) .cell))], [(7747742, 3183672396, 11), (7749033, 3184879079,
  11), (7750028, 3185811354, 10), (7750302, 3186068427, 10), (7751150, 3186864997, 10), (7783649, 3199584166, 2), (7784923, 3199906831, 2)])]

theorem run2_28Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 12 33 10 14 5 4096 9 3 0 4 1449983 1503231 [(0, 3), (0, 4), (0, 5), (0,
  6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12)] [(12, 13)] run2_28Hard run2_28Cuts 0 4 = true := by decide +kernel

theorem run2_28Table : hardAll true 66 0 run2_28Hard = true := by decide +kernel

theorem run2_28Codes : codes true 66 0 run2_28Cuts = true := by decide +kernel

def run2_29Hard : List Nat := []

def run2_29Cuts : Marks := [([(15, .cols .cell .cell)], [(1517068, 3212847097, 15), (1557514, 3215705738, 5)]),
  ([], [(3624503, 3211323467, 13), (3638252, 3213044646, 9)]),
  ([(7, .cols (.cols .cell .cell) .cell)], [(5714108, 3207799322, 14), (5746565, 3212383536, 7), (5747491, 3212520427, 6), (5748017, 3212598346, 6),
  (5748293, 3212639277, 6), (5752974, 3213087654, 5)]),
  ([], [(7797451, 3203132954, 18), (7842083, 3209975090, 7), (7857378, 3212274811, 3)])]

theorem run2_29Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 12 33 10 14 5 4096 9 3 0 4 1503231 1581055 [(0, 10), (0, 11), (0, 12)]
  [(12, 19)] run2_29Hard run2_29Cuts 0 4 = true := by decide +kernel

theorem run2_29Table : hardAll true 66 0 run2_29Hard = true := by decide +kernel

theorem run2_29Codes : codes true 66 0 run2_29Cuts = true := by decide +kernel

def run2_30Hard : List Nat := []

def run2_30Cuts : Marks := [([(18, .cols .cell .cell)], [(1585916, 3217920342, 17), (1586671, 3217981879, 17), (1588670, 3218145522, 17), (1595319, 3218697386, 15), (1602780,
  3219330953, 13)]),
  ([], [(3686289, 3216726980, 17), (3711582, 3218898301, 10), (3713518, 3219072186, 10)]),
  ([], [(5839638, 3220584828, 3)]),
  ([], [(7915162, 3217424776, 8)])]

theorem run2_30Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 12 33 10 14 5 4096 9 3 0 4 1581055 1658879 [(0, 11), (0, 12)] [(12,
  19)] run2_30Hard run2_30Cuts 0 4 = true := by decide +kernel

theorem run2_30Table : hardAll true 66 0 run2_30Hard = true := by decide +kernel

theorem run2_30Codes : codes true 66 0 run2_30Cuts = true := by decide +kernel

def run2_31Hard : List Nat := []

def run2_31Cuts : Marks := [([], []),
  ([], [(3764651, 3222680155, 16), (3814843, 3225728256, 4)]),
  ([], [(5893527, 3223912178, 9), (5912839, 3225170545, 4)]),
  ([], [(8025097, 3225701810, 0)])]

theorem run2_31Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 12 33 10 14 5 4096 9 3 0 4 1658879 1736703 [(0, 12)] [(12, 19)]
  run2_31Hard run2_31Cuts 0 4 = true := by decide +kernel

theorem run2_31Table : hardAll true 66 0 run2_31Hard = true := by decide +kernel

theorem run2_31Codes : codes true 66 0 run2_31Cuts = true := by decide +kernel

def run2_32Hard : List Nat := []

def run2_32Cuts : Marks := [([(13, .cols .cell .cell)], []),
  ([], [(3854074, 3228662636, 14)]),
  ([], [(5935963, 3226837255, 17), (5959108, 3228714834, 12), (5996358, 3230957985, 3), (6000799, 3231200290, 1)]),
  ([], [])]

theorem run2_32Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 12 33 10 14 5 4096 9 3 0 4 1736703 1814527 [(0, 11), (0, 12)] [(12,
  19)] run2_32Hard run2_32Cuts 0 4 = true := by decide +kernel

theorem run2_32Table : hardAll true 66 0 run2_32Hard = true := by decide +kernel

theorem run2_32Codes : codes true 66 0 run2_32Cuts = true := by decide +kernel

def run2_33Hard : List Nat := []

def run2_33Cuts : Marks := [([], [(1864168, 3235794408, 6)]),
  ([], []),
  ([], [(6043222, 3233924732, 10), (6058126, 3235104751, 6)]),
  ([], [])]

theorem run2_33Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 12 33 10 14 5 4096 9 3 0 4 1814527 1892351 [(0, 12)] [(12, 19)]
  run2_33Hard run2_33Cuts 0 4 = true := by decide +kernel

theorem run2_33Table : hardAll true 66 0 run2_33Hard = true := by decide +kernel

theorem run2_33Codes : codes true 66 0 run2_33Cuts = true := by decide +kernel

def run2_34Hard : List Nat := []

def run2_34Cuts : Marks := [([], [(1897279, 3238514708, 17), (1909020, 3239219891, 14)]),
  ([], []),
  ([(18, .cols .cell .cell)], [(6127068, 3240617051, 9), (6148606, 3242668313, 3)]),
  ([], [(8185534, 3237745335, 18), (8222659, 3240356344, 9), (8235063, 3241446735, 6)])]

theorem run2_34Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 12 33 10 14 5 4096 9 3 0 4 1892351 1970175 [(0, 11), (0, 12)] [(12,
  19)] run2_34Hard run2_34Cuts 0 4 = true := by decide +kernel

theorem run2_34Table : hardAll true 66 0 run2_34Hard = true := by decide +kernel

theorem run2_34Codes : codes true 66 0 run2_34Cuts = true := by decide +kernel

def run2_35Hard : List Nat := []

def run2_35Cuts : Marks := [([], []),
  ([], [(4139536, 3255916780, 1)]),
  ([(4, .cols .cell .cell), (9, .cols .cell .cell)], [(6184405, 3247132204, 14)]),
  ([(2, .cols .cell .cell)], [(8285414, 3247453209, 13)])]

theorem run2_35Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 12 33 10 14 5 4096 9 3 0 4 1970175 2047999 [(0, 11), (0, 12)] [(12,
  19)] run2_35Hard run2_35Cuts 0 4 = true := by decide +kernel

theorem run2_35Table : hardAll true 66 0 run2_35Hard = true := by decide +kernel

theorem run2_35Codes : codes true 66 0 run2_35Cuts = true := by decide +kernel

def run2_36Hard : List Nat := []

def run2_36Cuts : Marks := [([(20, .cols .cell .cell)], []),
  ([(20, .cols .cell .cell)], []),
  ([], []),
  ([], [])]

theorem run2_36Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 12 33 10 14 5 4096 9 3 0 4 2047999 2091519 [(0, 9), (0, 10), (0, 11),
  (0, 12)] [(12, 4), (11, 8), (10, 8), (9, 5)] run2_36Hard run2_36Cuts 0 4 = true := by decide +kernel

theorem run2_36Table : hardAll true 66 0 run2_36Hard = true := by decide +kernel

theorem run2_36Codes : codes true 66 0 run2_36Cuts = true := by decide +kernel

def run2_37Hard : List Nat := []

def run2_37Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run2_37Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 9 33 10 14 5 4096 9 3 0 4 2091519 2096831 [(0, 5), (0, 6), (0, 7), (0,
  8), (0, 9)] [(9, 3), (8, 8), (7, 8), (6, 8), (5, 6)] run2_37Hard run2_37Cuts 0 4 = true := by decide +kernel

theorem run2_37Table : hardAll true 66 0 run2_37Hard = true := by decide +kernel

theorem run2_37Codes : codes true 66 0 run2_37Cuts = true := by decide +kernel

def run2_38Hard : List Nat := []

def run2_38Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run2_38Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 5 33 10 14 5 4096 9 3 0 4 2096831 2097135 [(0, 1), (0, 2), (0, 3), (0,
  4), (0, 5)] [(5, 2), (4, 8), (3, 8), (2, 8), (1, 8)] run2_38Hard run2_38Cuts 0 4 = true := by decide +kernel

theorem run2_38Table : hardAll true 66 0 run2_38Hard = true := by decide +kernel

theorem run2_38Codes : codes true 66 0 run2_38Cuts = true := by decide +kernel

def run2_39Hard : List Nat := []

def run2_39Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run2_39Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 1 33 10 14 5 4096 9 3 0 4 2097135 2097152 [(0, 0), (0, 1)] [(1, 1), (0,
  15)] run2_39Hard run2_39Cuts 0 4 = true := by decide +kernel

theorem run2_39Table : hardAll true 66 0 run2_39Hard = true := by decide +kernel

theorem run2_39Codes : codes true 66 0 run2_39Cuts = true := by decide +kernel

def run3_0Hard : List Nat := []

def run3_0Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run3_0Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 2 33 10 11 5 8192 9 3 0 8 1 51 [(0, 0), (0, 1), (0, 2)] [(0, 14), (1,
  8), (2, 5)] run3_0Hard run3_0Cuts 0 8 = true := by decide +kernel

theorem run3_0Table : hardAll true 67 0 run3_0Hard = true := by decide +kernel

theorem run3_0Codes : codes true 67 0 run3_0Cuts = true := by decide +kernel

def run3_1Hard : List Nat := []

def run3_1Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run3_1Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 5 33 10 11 5 8192 9 3 0 8 51 511 [(0, 2), (0, 3), (0, 4), (0, 5)] [(2,
  3), (3, 8), (4, 8), (5, 8)] run3_1Hard run3_1Cuts 0 8 = true := by decide +kernel

theorem run3_1Table : hardAll true 67 0 run3_1Hard = true := by decide +kernel

theorem run3_1Codes : codes true 67 0 run3_1Cuts = true := by decide +kernel

end AsIf.Digamma
