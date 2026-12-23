import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run3. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run3_19Hard : List Nat := []

def run3_19Cuts : Marks := [([(1, .cols (.cols .cell (.cols .cell (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell))) (.cols (.cols (.cols .cell .cell) .cell) (.cols
  (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols .cell .cell)) (.cols
  (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell) (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell (.cols (.cols
  (.cols .cell .cell) .cell) .cell))))) (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols (.cols .cell .cell)
  (.cols .cell .cell)))) (.cols (.cols (.cols (.cols .cell (.cols .cell .gone)) .gone) (.cols (.cols .gone (.cols .gone .cell)) (.cols .cell (.cols
  .cell .cell)))) (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell))) (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell (.cols
  .cell (.cols .cell .cell))) .cell))) (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) .cell))) (.cols (.cols (.cols .cell .cell)
  (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols .cell .cell)))))))], [(1780994, 1031846708, 0), (1782377, 1026611137, 0), (1784188,
  1015877747, 0), (1784363, 1014029110, 0), (1784764, 1007823296, 0), (1784951, 1003218106, 0), (1785002, 1001636670, 0), (1785147, 996032593, 0),
  (1785202, 992618646, 0), (1785216, 991749508, 0), (1785218, 991625341, 0), (1785240, 990259431, 0), (1785241, 990197341, 0), (1785248, 989669664,
  0), (1785282, 985447083, 0), (1785354, 969999334, 0), (1785375, 952568632, 0), (1785376, 950580555, 0), (1785377, 948592470, 0), (1785378,
  945296049, 0), (1785379, 941319844, 0), (1785380, 935163145, 0), (1785381, 923285839, 0), (1785382, 3067408248, 0), (1785383, 3081671815, 0),
  (1785384, 3088316074, 0), (1785385, 3092292385, 0), (1785386, 3095832533, 0), (1785394, 3107761566, 0), (1785443, 3127444173, 0), (1785468,
  3131304956, 0), (1785766, 3149292052, 0)]),
  ([(1, .cols (.cols .cell .cell) (.cols .cell .cell))], [(2826475, 1045219033, 0), (2831275, 1040659283, 0), (2831653, 1040296149, 0), (2833450,
  1036935658, 0)]),
  ([(1, .cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell))], []),
  ([(1, .cols .cell .cell)], []),
  ([], []),
  ([], [(7026100, 1054608652, 0)]),
  ([], [(8073485, 1057141436, 0)])]

theorem run3_19Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 13 33 10 11 5 8192 9 3 0 8 729087 737279 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13)] [(13, 1)] run3_19Hard run3_19Cuts 1 8 = true :=
  by decide +kernel

theorem run3_19Table : hardAll true 67 0 run3_19Hard = true := by decide +kernel

theorem run3_19Codes : codes true 67 0 run3_19Cuts = true := by decide +kernel

def run3_20Hard : List Nat := []

def run3_20Cuts : Marks := [([(1, .cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell))], [(738158, 3187358815, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell) (.cols .cell .cell)) (.cols (.cols (.cols .cell
  .cell) .cell) (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell))
  (.cols (.cols .cell .cell) .cell)))) (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols .cell .cell))], [(1786303, 3160069535, 0), (1786522,
  3162996022, 0), (1787335, 3169353821, 0), (1788152, 3173330139, 0), (1788480, 3174620718, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell)))) (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell)))
  (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols .cell (.cols .cell (.cols .cell .cell)))) (.cols (.cols (.cols .cell .cell)
  (.cols .cell (.cols .cell (.cols (.cols .cell .cell) (.cols .cell (.cols (.cols .cell .cell) (.cols .cell .gone))))))) (.cols (.cols (.cols (.cols
  (.cols (.cols .gone (.cols .gone (.cols .cell .cell))) (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell))) (.cols (.cols (.cols .cell
  (.cols .cell .cell)) .cell) (.cols .cell .cell))) (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell))) (.cols (.cols (.cols .cell (.cols
  .cell .cell)) .cell) (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols .cell .cell)))))) (.cols (.cols (.cols (.cols (.cols (.cols (.cols
  .cell (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell
  .cell) .cell)) (.cols (.cols (.cols .cell .cell) .cell) .cell))))], [(2839689, 1008334076, 0), (2839710, 1007999095, 0), (2840072, 997367910, 0),
  (2840131, 993596356, 0), (2840154, 992125809, 0), (2840271, 977392494, 0), (2840290, 971981852, 0), (2840297, 968398885, 0), (2840299, 967375160,
  0), (2840305, 963917929, 0), (2840308, 960846631, 0), (2840317, 946014582, 0), (2840318, 941919308, 0), (2840319, 936123935, 0), (2840320,
  924731133, 0), (2840321, 3065470237, 0), (2840322, 3081425459, 0), (2840323, 3088311971, 0), (2840324, 3092407359, 0), (2840331, 3106010470, 0),
  (2840332, 3107034355, 0), (2840341, 3114211550, 0), (2840347, 3117283383, 0), (2840382, 3127883145, 0), (2840662, 3148270006, 0), (2840944,
  3155714690, 0), (2841288, 3161238179, 0), (2841981, 3167448813, 0)])]

theorem run3_20Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 11 33 10 11 5 8192 9 3 0 8 737279 745471 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11)] [(13, 1)] run3_20Hard run3_20Cuts 0 3 = true := by decide +kernel

theorem run3_20Table : hardAll true 67 0 run3_20Hard = true := by decide +kernel

theorem run3_20Codes : codes true 67 0 run3_20Cuts = true := by decide +kernel

def run3_21Hard : List Nat := []

def run3_21Cuts : Marks := [([(1, .cols (.cols .cell (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell))) (.cols .cell (.cols .cell .cell)))], [(3887690, 1037280492,
  0), (3891181, 1028758610, 0)]),
  ([], [(4939015, 1041261838, 0)]),
  ([(1, .cols .cell .cell)], []),
  ([(1, .cols .cell .cell)], [(7030000, 1052713367, 0)]),
  ([(1, .cols .cell .cell)], [(8081080, 1053615212, 0)])]

theorem run3_21Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 13 33 10 11 5 8192 9 3 0 8 737279 745471 [(0, 7), (0, 8), (0, 9), (0,
  10), (0, 11), (0, 12), (0, 13)] [(13, 1)] run3_21Hard run3_21Cuts 3 8 = true := by decide +kernel

theorem run3_21Table : hardAll true 67 0 run3_21Hard = true := by decide +kernel

theorem run3_21Codes : codes true 67 0 run3_21Cuts = true := by decide +kernel

def run3_22Hard : List Nat := []

def run3_22Cuts : Marks := [([(1, .cols (.cols .cell (.cols .cell .cell)) .cell)], [(747226, 3196305722, 0)]),
  ([(1, .cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell))], [(1794075, 3187890551, 0), (1801313, 3195330415, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols .cell (.cols .cell (.cols (.cols .cell (.cols (.cols (.cols (.cols
  .cell .cell) .cell) .cell) .cell)) .cell)))) (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell)) (.cols .cell .cell))], [(2843195,
  3174078220, 0), (2844084, 3177689358, 0), (2845287, 3180941370, 0)])]

theorem run3_22Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 12 33 10 11 5 8192 9 3 0 8 745471 753663 [(0, 2), (0, 3), (0, 4), (0,
  5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12)] [(13, 1)] run3_22Hard run3_22Cuts 0 3 = true := by decide +kernel

theorem run3_22Table : hardAll true 67 0 run3_22Hard = true := by decide +kernel

theorem run3_22Codes : codes true 67 0 run3_22Cuts = true := by decide +kernel

def run3_23Hard : List Nat := []

def run3_23Cuts : Marks := [([(1, .cols (.cols (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell)) (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols
  (.cols .cell .cell) .cell)) (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell))) (.cols .cell .cell)) (.cols
  (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)))) (.cols (.cols (.cols (.cols (.cols .cell (.cols
  .cell .cell)) (.cols (.cols (.cols (.cols .cell .cell) .cell) .gone) (.cols .gone (.cols (.cols .cell .cell) .cell)))) (.cols (.cols (.cols (.cols
  (.cols .cell .cell) .cell) .cell) (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols (.cols .cell .cell)
  .cell))) (.cols (.cols (.cols .cell (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell))) (.cols (.cols .cell .cell) .cell)) (.cols .cell
  .cell)))) (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols .cell
  .cell)))))) (.cols (.cols (.cols (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols .cell .cell)) .cell)) (.cols (.cols .cell .cell) .cell))
  (.cols (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)) (.cols (.cols .cell .cell) .cell))) (.cols (.cols .cell .cell) (.cols (.cols
  .cell (.cols .cell .cell)) .cell))))], [(3891474, 1027572870, 0), (3891720, 1026576070, 0), (3893417, 1015925987, 0), (3894321, 996567337, 0),
  (3894324, 996370303, 0), (3894333, 995779187, 0), (3894348, 994793938, 0), (3894384, 992429049, 0), (3894401, 991312153, 0), (3894500, 978045669,
  0), (3894517, 973575603, 0), (3894538, 961366040, 0), (3894541, 958210230, 0), (3894546, 949599578, 0), (3894547, 947078565, 0), (3894548,
  942870656, 0), (3894549, 937801360, 0), (3894550, 927635437, 0), (3894551, 3059283544, 0), (3894552, 3080423861, 0), (3894553, 3087923812, 0),
  (3894554, 3092131841, 0), (3894555, 3095868121, 0), (3894564, 3109294879, 0), (3894612, 3128274378, 0), (3894651, 3133743037, 0), (3894733,
  3140936338, 0), (3894880, 3148170704, 0), (3895162, 3155789489, 0), (3895330, 3158560220, 0), (3895616, 3162893722, 0), (3897195, 3173440812, 0)])]

theorem run3_23Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 9 33 10 11 5 8192 9 3 0 8 745471 753663 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9)] [(13, 1)] run3_23Hard run3_23Cuts 3 4 = true := by decide +kernel

theorem run3_23Table : hardAll true 67 0 run3_23Hard = true := by decide +kernel

theorem run3_23Codes : codes true 67 0 run3_23Cuts = true := by decide +kernel

def run3_24Hard : List Nat := []

def run3_24Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.cols .cell (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell)) .cell) .cell) (.cols .cell .cell))
  (.cols (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell) (.cols .cell (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) (.cols .cell
  .cell))))))], [(4941173, 1037964016, 0), (4943007, 1034212905, 0), (4945800, 1025074180, 0), (4946433, 1021457868, 0), (4947131, 1015616340, 0),
  (4947203, 1015003702, 0), (4947921, 999246457, 0)]),
  ([(1, .cols (.cols .cell .cell) (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell))], [(5989692, 1044027828, 0)]),
  ([(1, .cols (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell))], []),
  ([(1, .cols .cell (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell)))], [])]

theorem run3_24Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 12 33 10 11 5 8192 9 3 0 8 745471 753663 [(0, 4), (0, 5), (0, 6), (0,
  7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12)] [(13, 1)] run3_24Hard run3_24Cuts 4 8 = true := by decide +kernel

theorem run3_24Table : hardAll true 67 0 run3_24Hard = true := by decide +kernel

theorem run3_24Codes : codes true 67 0 run3_24Cuts = true := by decide +kernel

def run3_25Hard : List Nat := []

def run3_25Cuts : Marks := [([(1, .cols .cell .cell)], [(758086, 3201981231, 0)]),
  ([(1, .cols .cell .cell)], []),
  ([(1, .cols (.cols .cell .cell) (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)))], []),
  ([(1, .cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell .cell))], [(3900081, 3182410470, 0)])]

theorem run3_25Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 12 33 10 11 5 8192 9 3 0 8 753663 761855 [(0, 8), (0, 9), (0, 10), (0,
  11), (0, 12)] [(13, 1)] run3_25Hard run3_25Cuts 0 4 = true := by decide +kernel

theorem run3_25Table : hardAll true 67 0 run3_25Hard = true := by decide +kernel

theorem run3_25Codes : codes true 67 0 run3_25Cuts = true := by decide +kernel

def run3_26Hard : List Nat := []

def run3_26Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell))) (.cols
  (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols
  (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)))) (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .gone) .gone))
  (.cols .gone (.cols (.cols .gone .cell) .cell))) (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell))))) (.cols (.cols (.cols (.cols
  (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols .cell .cell)) (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols
  .cell .cell))) (.cols .cell (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell))) (.cols .cell (.cols .cell (.cols (.cols .cell (.cols
  .cell .cell)) .cell))))) (.cols (.cols (.cols .cell .cell) (.cols .cell (.cols .cell (.cols .cell .cell)))) (.cols .cell .cell))) (.cols (.cols
  .cell (.cols .cell .cell)) .cell)) (.cols (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell)) (.cols .cell .cell))) (.cols
  (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols .cell .cell)) (.cols .cell .cell)))], [(4948119, 983966469, 0), (4948141, 980534819,
  0), (4948150, 978108321, 0), (4948167, 973524643, 0), (4948173, 970735038, 0), (4948177, 968577837, 0), (4948186, 962758036, 0), (4948192,
  956270658, 0), (4948196, 947369383, 0), (4948197, 943054522, 0), (4948198, 937955183, 0), (4948199, 927515264, 0), (4948200, 3061475534, 0),
  (4948201, 3080911774, 0), (4948202, 3088274727, 0), (4948203, 3092589716, 0), (4948206, 3100465581, 0), (4948207, 3102623119, 0), (4948209,
  3105361593, 0), (4948229, 3119555933, 0), (4948255, 3127072282, 0), (4948282, 3131653495, 0), (4948296, 3133542110, 0), (4948521, 3148177057, 0),
  (4949410, 3164346677, 0), (4949542, 3165466194, 0), (4949936, 3168812173, 0), (4950692, 3173072349, 0), (4953980, 3183250115, 0)])]

theorem run3_26Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 10 33 10 11 5 8192 9 3 0 8 753663 761855 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10)] [(13, 1)] run3_26Hard run3_26Cuts 4 5 = true := by decide +kernel

theorem run3_26Table : hardAll true 67 0 run3_26Hard = true := by decide +kernel

theorem run3_26Codes : codes true 67 0 run3_26Cuts = true := by decide +kernel

def run3_27Hard : List Nat := []

def run3_27Cuts : Marks := [([(1, .cols (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell (.cols .cell (.cols (.cols .cell (.cols (.cols .cell .cell)
  .cell)) .cell))) (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)))) (.cols (.cols (.cols (.cols (.cols .cell (.cols .cell (.cols .cell
  .cell))) (.cols .cell (.cols .cell .cell))) (.cols (.cols (.cols .cell .cell) (.cols (.cols (.cols .cell .cell) (.cols (.cols (.cols .cell .cell)
  .cell) (.cols .cell (.cols .cell .cell)))) (.cols (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols .cell (.cols .cell (.cols
  .cell .cell)))) (.cols (.cols (.cols .cell .gone) .gone) (.cols (.cols .gone (.cols .cell .cell)) (.cols .cell (.cols .cell .cell))))) (.cols (.cols
  (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) .cell)) (.cols .cell (.cols .cell .cell)))))) (.cols (.cols (.cols (.cols (.cols .cell
  .cell) (.cols (.cols .cell (.cols .cell .cell)) .cell)) (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell (.cols .cell .cell)) .cell)) (.cols
  (.cols .cell .cell) (.cols .cell (.cols .cell .cell)))))) (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell .cell)))
  (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell))) (.cols (.cols (.cols .cell .cell) (.cols (.cols (.cols .cell .cell) (.cols (.cols (.cols
  .cell .cell) .cell) .cell)) .cell)) (.cols .cell .cell))))], [(5999543, 1022276449, 0), (6000096, 1017543104, 0), (6000539, 1012461938, 0),
  (6000649, 1010571492, 0), (6000905, 1005702703, 0), (6001173, 994696203, 0), (6001304, 981466676, 0), (6001333, 973463073, 0), (6001339, 970535489,
  0), (6001343, 968327345, 0), (6001347, 966119157, 0), (6001353, 960923663, 0), (6001355, 958715373, 0), (6001356, 957611221, 0), (6001358,
  954504484, 0), (6001361, 947846158, 0), (6001362, 943429412, 0), (6001363, 938501189, 0), (6001364, 928199724, 0), (6001365, 3060367918, 0),
  (6001366, 3080977103, 0), (6001367, 3088409282, 0), (6001368, 3092826164, 0), (6001369, 3096319710, 0), (6001375, 3106677808, 0), (6001380,
  3112186379, 0), (6001388, 3116603631, 0), (6001402, 3122448216, 0), (6001469, 3134950545, 0), (6001520, 3139666946, 0), (6001530, 3140357636, 0),
  (6001690, 3148570738, 0), (6001792, 3152097141, 0), (6001924, 3155390025, 0), (6002208, 3160307479, 0), (6002758, 3166178133, 0), (6004455,
  3175940201, 0)]),
  ([(1, .cols (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) (.cols .cell (.cols
  .cell .cell)))))], [(7045369, 1041231641, 0), (7046743, 1039369126, 0), (7049331, 1033839571, 0), (7051459, 1026677784, 0)])]

theorem run3_27Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 10 33 10 11 5 8192 9 3 0 8 753663 761855 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10)] [(13, 1)] run3_27Hard run3_27Cuts 5 7 = true := by decide +kernel

theorem run3_27Table : hardAll true 67 0 run3_27Hard = true := by decide +kernel

theorem run3_27Codes : codes true 67 0 run3_27Cuts = true := by decide +kernel

def run3_28Hard : List Nat := []

def run3_28Cuts : Marks := [([(1, .cols (.cols .cell .cell) (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell)))], [(8094636, 1044771067,
  0)])]

theorem run3_28Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 11 33 10 11 5 8192 9 3 0 8 753663 761855 [(0, 8), (0, 9), (0, 10), (0,
  11)] [(13, 1)] run3_28Hard run3_28Cuts 7 8 = true := by decide +kernel

theorem run3_28Table : hardAll true 67 0 run3_28Hard = true := by decide +kernel

theorem run3_28Codes : codes true 67 0 run3_28Cuts = true := by decide +kernel

def run3_29Hard : List Nat := []

def run3_29Cuts : Marks := [([(1, .cols .cell (.cols .cell .cell))], [(763338, 3204643722, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))], []),
  ([(1, .cols (.cols .cell .cell) .cell)], [(2862711, 3199495888, 0)]),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) (.cols .cell .cell))], [(4962043, 3194391619, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))) (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell)
  .cell)) (.cols .cell .cell)) (.cols .cell .cell)) (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) .cell))], [(6005676,
  3180295194, 0)])]

theorem run3_29Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 12 33 10 11 5 8192 9 3 0 8 761855 770047 [(0, 5), (0, 6), (0, 7), (0,
  8), (0, 9), (0, 10), (0, 11), (0, 12)] [(13, 1)] run3_29Hard run3_29Cuts 0 6 = true := by decide +kernel

theorem run3_29Table : hardAll true 67 0 run3_29Hard = true := by decide +kernel

theorem run3_29Codes : codes true 67 0 run3_29Cuts = true := by decide +kernel

def run3_30Hard : List Nat := []

def run3_30Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.cols .cell .cell) (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols (.cols (.cols .cell .cell)
  .cell) .cell) .cell)) (.cols (.cols .cell (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell))) (.cols .cell (.cols .cell (.cols (.cols
  .cell .cell) .cell))))) (.cols (.cols (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols .cell .cell)))
  (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols .cell .gone))) (.cols .gone (.cols .gone (.cols .gone .cell)))) (.cols
  (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell))))) (.cols (.cols (.cols
  (.cols .cell .cell) (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols .cell .cell)) (.cols (.cols (.cols .cell (.cols .cell (.cols .cell
  .cell))) .cell) (.cols .cell .cell)))) (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) .cell))))) (.cols (.cols (.cols (.cols
  (.cols (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))) .cell) (.cols .cell .cell)) (.cols .cell .cell)) (.cols (.cols (.cols (.cols
  (.cols (.cols .cell .cell) .cell) .cell) .cell) .cell) .cell)) (.cols (.cols .cell .cell) (.cols .cell .cell)))) (.cols (.cols (.cols .cell .cell)
  (.cols (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)) (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell))) (.cols (.cols .cell
  (.cols .cell .cell)) (.cols .cell .cell)))], [(7053674, 1005616225, 0), (7053968, 992283585, 0), (7054055, 982445574, 0), (7054080, 976372614, 0),
  (7054081, 976090538, 0), (7054098, 969511549, 0), (7054110, 960791917, 0), (7054112, 958534958, 0), (7054118, 946540433, 0), (7054119, 942026339,
  0), (7054120, 935500346, 0), (7054121, 920870396, 0), (7054122, 3072448214, 0), (7054123, 3084562052, 0), (7054124, 3090299110, 0), (7054125,
  3094813346, 0), (7054126, 3097361979, 0), (7054167, 3125036903, 0), (7054168, 3125319106, 0), (7054178, 3128141218, 0), (7054223, 3134896662, 0),
  (7054260, 3138729413, 0), (7054283, 3140352960, 0), (7054288, 3140705932, 0), (7054300, 3141553100, 0), (7054323, 3143176987, 0), (7054346,
  3144801069, 0), (7054399, 3147136131, 0), (7054415, 3147701243, 0), (7054473, 3149750169, 0), (7055093, 3162704605, 0), (7055122, 3162961612, 0),
  (7055273, 3164300452, 0), (7056079, 3171179339, 0), (7057061, 3175564402, 0), (7058428, 3180494650, 0)])]

theorem run3_30Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 10 33 10 11 5 8192 9 3 0 8 761855 770047 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10)] [(13, 1)] run3_30Hard run3_30Cuts 6 7 = true := by decide +kernel

theorem run3_30Table : hardAll true 67 0 run3_30Hard = true := by decide +kernel

theorem run3_30Codes : codes true 67 0 run3_30Cuts = true := by decide +kernel

def run3_31Hard : List Nat := []

def run3_31Cuts : Marks := [([(1, .cols (.cols .cell (.cols (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell)))
  (.cols (.cols (.cols (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell (.cols
  .cell (.cols (.cols (.cols .cell .cell) .cell) .cell))) (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)))))) (.cols (.cols
  (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols (.cols .cell .cell) (.cols .cell
  .gone))))) (.cols (.cols (.cols .gone (.cols .gone (.cols .gone .cell))) (.cols (.cols .cell .cell) (.cols .cell .cell))) (.cols (.cols (.cols .cell
  .cell) .cell) (.cols .cell .cell)))) (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) (.cols (.cols .cell .cell) .cell))) (.cols
  (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell) (.cols .cell .cell))) (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols
  .cell .cell)))) (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)) (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell)))
  (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell))))], [(8103465, 1028698263, 0), (8104117, 1025806842, 0), (8104677,
  1023220802, 0), (8105386, 1016891180, 0), (8105909, 1009392080, 0), (8106019, 1007418292, 0), (8106083, 1005905788, 0), (8106150, 1003499403, 0),
  (8106227, 1000732795, 0), (8106361, 993586597, 0), (8106399, 990853133, 0), (8106471, 981489095, 0), (8106508, 968638902, 0), (8106516, 963373943,
  0), (8106519, 959918613, 0), (8106526, 946908528, 0), (8106527, 942301201, 0), (8106528, 935863604, 0), (8106529, 921577555, 0), (8106530,
  3072467576, 0), (8106531, 3084758206, 0), (8106532, 3090490424, 0), (8106533, 3095097898, 0), (8106534, 3097550875, 0), (8106558, 3120244160, 0),
  (8106577, 3125875566, 0), (8106587, 3128755997, 0), (8106608, 3131878094, 0), (8107593, 3163714809, 0), (8108137, 3168645319, 0), (8108162,
  3168872253, 0)])]

theorem run3_31Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 11 33 10 11 5 8192 9 3 0 8 761855 770047 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 11)] [(13, 1)] run3_31Hard run3_31Cuts 7 8 = true := by decide +kernel

theorem run3_31Table : hardAll true 67 0 run3_31Hard = true := by decide +kernel

theorem run3_31Codes : codes true 67 0 run3_31Cuts = true := by decide +kernel

def run3_32Hard : List Nat := []

def run3_32Cuts : Marks := [([(2, .cols .cell .cell)], []),
  ([(2, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(1825251, 3206735334, 1)]),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols .cell .cell)], [(2867886, 3202427959, 1), (2874536, 3205384288, 1)]),
  ([(1, .cols (.cols (.cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))) (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell))
  .cell)], []),
  ([(1, .cols .cell (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols .cell .cell))), (2, .cols .cell .cell)], [(4972005, 3201018369, 1)]),
  ([(1, .cols .cell .cell), (2, .cols (.cols .cell .cell) (.cols (.cols (.cols .cell .cell) .cell) .cell))], [(6016272, 3196002095, 1), (6022740,
  3199875714, 0)]),
  ([(1, .cols .cell .cell), (2, .cols (.cols (.cols (.cols (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell) .cell) .cell) .cell)
  (.cols .cell .cell)) (.cols .cell .cell))], [(7067524, 3194596598, 1), (7070532, 3197126129, 0)]),
  ([(1, .cols (.cols .cell (.cols (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)) (.cols .cell .cell))) (.cols (.cols .cell .cell)
  .cell)), (2, .cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell))], [(8110687, 3180352532, 1),
  (8114420, 3188350715, 1), (8115391, 3189494169, 1), (8119774, 3194734605, 0), (8120450, 3195554635, 0)])]

theorem run3_32Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 13 33 10 11 5 8192 9 3 0 8 770047 786431 [(0, 4), (0, 5), (0, 6), (0,
  7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13)] [(13, 2)] run3_32Hard run3_32Cuts 0 8 = true := by decide +kernel

theorem run3_32Table : hardAll true 67 0 run3_32Hard = true := by decide +kernel

theorem run3_32Codes : codes true 67 0 run3_32Cuts = true := by decide +kernel

def run3_33Hard : List Nat := []

def run3_33Cuts : Marks := [([(4, .cols .cell (.cols .cell (.cols .cell .cell)))], [(806360, 3215470029, 1), (810397, 3216200299, 1), (816642, 3217371348, 0)]),
  ([], []),
  ([(2, .cols (.cols .cell .cell) .cell), (3, .cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell)))], [(2891721, 3210777349, 3), (2899948,
  3213203562, 2)]),
  ([(2, .cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)), (4, .cols .cell .cell)], [(3953827, 3213432064, 1)]),
  ([], [(4983588, 3206315646, 3), (5006017, 3213436810, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell), (4, .cols .cell (.cols .cell .cell))], []),
  ([(4, .cols .cell (.cols (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell) .cell))], [(7090373, 3207138191, 2)]),
  ([(1, .cols .cell .cell), (3, .cols .cell .cell), (4, .cols .cell (.cols .cell (.cols .cell .cell)))], [])]

theorem run3_33Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 13 33 10 11 5 8192 9 3 0 8 786431 819199 [(0, 7), (0, 8), (0, 9), (0,
  10), (0, 11), (0, 12), (0, 13)] [(13, 4)] run3_33Hard run3_33Cuts 0 8 = true := by decide +kernel

theorem run3_33Table : hardAll true 67 0 run3_33Hard = true := by decide +kernel

theorem run3_33Codes : codes true 67 0 run3_33Cuts = true := by decide +kernel

def run3_34Hard : List Nat := []

def run3_34Cuts : Marks := [([], [(830019, 3220067696, 5)]),
  ([], [(1882289, 3220006040, 5), (1889136, 3221384676, 4), (1915468, 3224810290, 1)]),
  ([], [(2919335, 3216820240, 6), (2923879, 3217744030, 6)]),
  ([], [(3971973, 3216932898, 6)]),
  ([], [(5054205, 3222748441, 2)]),
  ([(7, .cols .cell .cell)], [(6081830, 3218423620, 4), (6100631, 3222152694, 2)]),
  ([(7, .cols .cell .cell)], []),
  ([(3, .cols (.cols .cell .cell) .cell), (7, .cols .cell .cell)], [(8183503, 3218377372, 4), (8212915, 3223797545, 0)])]

theorem run3_34Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 13 33 10 11 5 8192 9 3 0 8 819199 876543 [(0, 11), (0, 12), (0, 13)]
  [(13, 7)] run3_34Hard run3_34Cuts 0 8 = true := by decide +kernel

theorem run3_34Table : hardAll true 67 0 run3_34Hard = true := by decide +kernel

theorem run3_34Codes : codes true 67 0 run3_34Cuts = true := by decide +kernel

end AsIf.Digamma
