import AsIf.MathCore.DigammaCodes
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run0. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run0_45Hard : List Nat := [4804666]

def run0_45Cuts : Marks := [([(1, .cols (.cols .cell (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell)))) (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols
  (.cols .cell .cell) .cell) .cell)) (.cols (.cols .cell (.cols .cell (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols .cell .cell)) .cell))))
  (.cols (.cols (.cols .cell .cell) .cell) .cell)))), (2, .cols (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell
  .cell)) (.cols .cell (.cols (.cols .cell .cell) .cell)))], [(4785681, 1022612232, 1), (4786069, 1022366493, 1), (4787343, 1021559483, 1), (4788196,
  1021019051, 1), (4792019, 1018595906, 1), (4796108, 1016002300, 1), (4798944, 1013383073, 1), (4799011, 1013298001, 1), (4802136, 1009328973, 0),
  (4803069, 1008143537, 0), (4804445, 1006156778, 0), (4805108, 1004471332, 0), (4805682, 1003011971, 0), (4805728, 1002895012, 0), (4805884,
  1002498362, 0), (4806193, 1001712653, 0), (4807908, 996457701, 0), (4808050, 995735301, 0), (4808096, 995501281, 0), (4808216, 994890781, 0)])]

theorem run0_45Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 12 33 10 22 5 16384 9 3 0 1 4784127 4808703 [(0, 4), (0, 5), (0, 6),
  (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12)] [(14, 1), (13, 1)] run0_45Hard run0_45Cuts 0 1 = true := by decide +kernel

theorem run0_45Table : hardAll true 64 0 run0_45Hard = true := by decide +kernel

theorem run0_45Codes : codes true 64 0 run0_45Cuts = true := by decide +kernel

def run0_46Hard : List Nat := [4810854, 4810855]

def run0_46Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell))) (.cols (.cols (.cols (.cols .cell
  .cell) .cell) (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell))) (.cols (.cols
  (.cols .cell .cell) (.cols .cell (.cols (.cols .cell .cell) .cell))) (.cols (.cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))
  (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols .cell (.cols .cell (.cols .cell .cell)))))))) (.cols (.cols (.cols (.cols (.cols (.cols
  (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols .cell .cell)) (.cols .cell (.cols (.cols .cell .cell) (.cols .cell .cell)))) (.cols
  (.cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))) (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols (.cols .cell
  (.cols .cell .gone)) .gone))) (.cols .gone (.cols (.cols .gone (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell))))) (.cols (.cols (.cols
  (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols .cell .cell)) (.cols .cell (.cols .cell (.cols .cell .cell)))) (.cols (.cols (.cols
  .cell .cell) .cell) .cell)) (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols .cell .cell)) (.cols .cell .cell)))) (.cols (.cols
  (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell)))) (.cols (.cols .cell .cell) .cell)) (.cols
  .cell (.cols .cell .cell)))) (.cols (.cols (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) .cell) (.cols .cell .cell))
  (.cols .cell .cell)) (.cols .cell (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell)))) (.cols (.cols (.cols (.cols .cell .cell) .cell)
  .cell) (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell))))) (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols (.cols
  .cell .cell) (.cols (.cols .cell .cell) .cell))) (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell))))], [(4809119, 990296339, 0),
  (4809742, 984396412, 0), (4809748, 984335344, 0), (4809831, 983490563, 0), (4810103, 979976928, 0), (4810144, 979142272, 0), (4810330, 975355708,
  0), (4810500, 970710982, 0), (4810509, 970344522, 0), (4810552, 968593650, 0), (4810563, 968145750, 0), (4810583, 967331384, 0), (4810597,
  966761325, 0), (4810599, 966679889, 0), (4810601, 966598451, 0), (4810639, 965051142, 0), (4810656, 964027923, 0), (4810692, 961096150, 0),
  (4810724, 958490113, 0), (4810737, 957431406, 0), (4810748, 956535575, 0), (4810755, 955629688, 0), (4810761, 954652415, 0), (4810762, 954489537,
  0), (4810763, 954326658, 0), (4810764, 954163779, 0), (4810765, 954000899, 0), (4810775, 952372107, 0), (4810789, 950091794, 0), (4810809,
  945755680, 0), (4810816, 943475353, 0), (4810826, 940217737, 0), (4810827, 939891976, 0), (4810829, 938956807, 0), (4810830, 938305283, 0),
  (4810833, 936350710, 0), (4810836, 934396136, 0), (4810837, 933744612, 0), (4810838, 933093086, 0), (4810839, 932441561, 0), (4810841, 931138511,
  0), (4810842, 929838482, 0), (4810843, 928535431, 0), (4810844, 927232379, 0), (4810845, 925929328, 0), (4810846, 924626276, 0), (4810847,
  923323223, 0), (4810848, 921293462, 0), (4810849, 918687356, 0), (4810850, 916081250, 0), (4810851, 912592015, 0), (4810852, 907379801, 0),
  (4810853, 898365508, 0), (4810856, 3056114825, 0), (4810857, 3061327043, 0), (4810858, 3064190592, 0), (4810859, 3066796702, 0), (4810860,
  3069402813, 0), (4810861, 3071119726, 0), (4810862, 3072422782, 0), (4810863, 3073725838, 0), (4810864, 3075028895, 0), (4810865, 3076331951, 0),
  (4810866, 3077635008, 0), (4810867, 3078778601, 0), (4810868, 3079430129, 0), (4810872, 3082036245, 0), (4810873, 3082687775, 0), (4810875,
  3083990834, 0), (4810876, 3084642363, 0), (4810884, 3088431175, 0), (4810886, 3089082705, 0), (4810888, 3089734236, 0), (4810891, 3090711534, 0),
  (4810898, 3092991895, 0), (4810901, 3093969194, 0), (4810905, 3095272260, 0), (4810906, 3095497190, 0), (4810916, 3097126025, 0), (4810935,
  3100220819, 0), (4810964, 3104364717, 0), (4810969, 3104771930, 0), (4811017, 3108681194, 0), (4811022, 3109088411, 0), (4811030, 3109739960, 0),
  (4811035, 3110147178, 0), (4811038, 3110391509, 0), (4811046, 3111043058, 0), (4811053, 3111613166, 0), (4811086, 3113237196, 0), (4811101,
  3113848029, 0), (4811104, 3113970196, 0), (4811112, 3114295976, 0), (4811186, 3117309455, 0), (4811193, 3117594515, 0), (4811213, 3118408978, 0),
  (4811246, 3119752846, 0), (4811433, 3123965219, 0), (4811442, 3124148481, 0), (4811462, 3124555730, 0), (4811471, 3124738993, 0), (4811532,
  3125981118, 0), (4811827, 3130469548, 0), (4812301, 3135296014, 0), (4812674, 3138216875, 0), (4812968, 3139713902, 0), (4813011, 3139932862, 0),
  (4813405, 3141939229, 0), (4813425, 3142041080, 0), (4813632, 3143095250, 0), (4813775, 3143823516, 0), (4814540, 3146723911, 0), (4815871,
  3150114113, 0), (4816197, 3150944599, 0), (4816359, 3151357315, 0), (4816885, 3152697452, 0)])]

theorem run0_46Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 9 33 10 22 5 16384 9 3 0 1 4808703 4816895 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9)] [(13, 1)] run0_46Hard run0_46Cuts 0 1 = true := by decide +kernel

theorem run0_46Table : hardAll true 64 0 run0_46Hard = true := by decide +kernel

theorem run0_46Codes1 : codes true 64 0 (someMarks 0 39 run0_46Cuts) = true := by decide +kernel

theorem run0_46Codes2 : codes true 64 0 (someMarks 39 78 run0_46Cuts) = true := by decide +kernel

theorem run0_46Codes3 : codes true 64 0 (someMarks 78 116 run0_46Cuts) = true := by decide +kernel

theorem run0_46Codes : codes true 64 0 run0_46Cuts = true := codes_whole (codes_join (codes_join run0_46Codes1 run0_46Codes2) run0_46Codes3) (by decide +kernel)

def run0_25Hard : List Nat := []

def run0_25Cuts : Marks := [([(1, .cols .cell (.cols .cell .cell)), (2, .cols (.cols (.cols .cell .cell) (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols (.cols .cell
  .cell) .cell)), (3, .cols (.cols (.cols (.cols (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell))) (.cols
  (.cols .cell .cell) .cell)) (.cols .cell .cell)) (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols .cell (.cols .cell (.cols .cell
  .cell))))) (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell))], [(4817922, 3154728253, 2), (4818626, 3155625356, 2), (4819697,
  3156990352, 2), (4820361, 3157836764, 2), (4821818, 3159694401, 2), (4822243, 3160236363, 2), (4822640, 3160742657, 2), (4822784, 3160926311, 2),
  (4823034, 3161245165, 2), (4823361, 3161662248, 2), (4823678, 3162066603, 2), (4830437, 3166599605, 2), (4834867, 3169429952, 1), (4836825,
  3170681702, 1), (4841125, 3172163100, 1), (4843335, 3172870411, 1), (4853704, 3176193148, 0), (4855353, 3176722201, 0)])]

theorem run0_25Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 13 33 10 22 5 16384 9 3 0 1 4816895 4866047 [(0, 6), (0, 7), (0, 8),
  (0, 9), (0, 10), (0, 11), (0, 12), (0, 13)] [(14, 3)] run0_25Hard run0_25Cuts 0 1 = true := by decide +kernel

theorem run0_25Table : hardAll true 64 0 run0_25Hard = true := by decide +kernel

theorem run0_25Codes : codes true 64 0 run0_25Cuts = true := by decide +kernel

def run0_26Hard : List Nat := []

def run0_26Cuts : Marks := [([(4, .cols (.cols .cell .cell) .cell), (5, .cols .cell .cell), (6, .cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)), (7, .cols .cell
  (.cols .cell (.cols .cell .cell))), (8, .cell), (9, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(4867086, 3179887030, 8), (4871983,
  3180674985, 8), (4887770, 3183220654, 7), (4900148, 3185222546, 6), (4907035, 3186338679, 6), (4910449, 3186892582, 6), (4930397, 3188904197, 5),
  (4932205, 3189051599, 4), (4948564, 3190388055, 3), (4948969, 3190421205, 3), (4955335, 3190942682, 3), (4984469, 3193339173, 1), (5006771,
  3195185061, 0)])]

theorem run0_26Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 14 33 10 22 5 16384 9 3 0 1 4866047 5013503 [(0, 11), (0, 12), (0, 13),
  (0, 14)] [(14, 9)] run0_26Hard run0_26Cuts 0 1 = true := by decide +kernel

theorem run0_26Table : hardAll true 64 0 run0_26Hard = true := by decide +kernel

theorem run0_26Codes : codes true 64 0 run0_26Cuts = true := by decide +kernel

def run0_27Hard : List Nat := []

def run0_27Cuts : Marks := [([(11, .cols .cell .cell), (12, .cols .cell .cell)], [(5014364, 3195815839, 11), (5016417, 3195986596, 11), (5026662, 3196449841, 11), (5050495,
  3197446865, 9), (5095003, 3199325712, 7), (5120681, 3200420169, 5), (5122314, 3200490039, 5), (5131885, 3200900211, 4)])]

theorem run0_27Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 14 33 10 22 5 16384 9 3 0 1 5013503 5210111 [(0, 13), (0, 14)] [(14,
  12)] run0_27Hard run0_27Cuts 0 1 = true := by decide +kernel

theorem run0_27Table : hardAll true 64 0 run0_27Hard = true := by decide +kernel

theorem run0_27Codes : codes true 64 0 run0_27Cuts = true := by decide +kernel

def run0_28Hard : List Nat := []

def run0_28Cuts : Marks := [([(14, .cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell))], [(5214841, 3204476410, 13), (5291706, 3206188888, 9), (5291812, 3206191280, 9),
  (5295467, 3206273812, 8), (5359369, 3207733955, 4), (5376691, 3208135578, 3), (5383176, 3208286601, 3)])]

theorem run0_28Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 14 33 10 22 5 16384 9 3 0 1 5210111 5439487 [(0, 11), (0, 12), (0, 14)]
  [(14, 14)] run0_28Hard run0_28Cuts 0 1 = true := by decide +kernel

theorem run0_28Table : hardAll true 64 0 run0_28Hard = true := by decide +kernel

theorem run0_28Codes : codes true 64 0 run0_28Cuts = true := by decide +kernel

def run0_29Hard : List Nat := []

def run0_29Cuts : Marks := [([(6, .cols .cell .cell)], [(5523591, 3211651926, 9), (5534306, 3211916745, 9), (5594748, 3213135364, 5)])]

theorem run0_29Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 14 33 10 22 5 16384 9 3 0 1 5439487 5685247 [(0, 13), (0, 14)] [(14,
  15)] run0_29Hard run0_29Cuts 0 1 = true := by decide +kernel

theorem run0_29Table : hardAll true 64 0 run0_29Hard = true := by decide +kernel

theorem run0_29Codes : codes true 64 0 run0_29Cuts = true := by decide +kernel

def run0_30Hard : List Nat := []

def run0_30Cuts : Marks := [([], [(5723775, 3214826941, 13), (5742674, 3215083749, 12), (5751131, 3215199466, 11), (5752267, 3215215047, 11), (5783041, 3215640657, 10),
  (5829416, 3216295218, 7), (5851383, 3216611049, 5), (5869506, 3216874517, 4), (5934139, 3217836535, 0), (5939467, 3217917462, 0)])]

theorem run0_30Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 14 33 10 22 5 16384 9 3 0 1 5685247 5947391 [(0, 14)] [(14, 16)]
  run0_30Hard run0_30Cuts 0 1 = true := by decide +kernel

theorem run0_30Table : hardAll true 64 0 run0_30Hard = true := by decide +kernel

theorem run0_30Codes : codes true 64 0 run0_30Cuts = true := by decide +kernel

def run0_31Hard : List Nat := []

def run0_31Cuts : Marks := [([(1, .cols .cell (.cols .cell .cell)), (2, .cols .cell .cell)], [(6008815, 3218994797, 10), (6028874, 3219315096, 9), (6031757, 3219361464, 8),
  (6166088, 3221423783, 0)])]

theorem run0_31Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 14 33 10 22 5 16384 9 3 0 1 5947391 6176767 [(0, 12), (0, 13), (0, 14)]
  [(14, 14)] run0_31Hard run0_31Cuts 0 1 = true := by decide +kernel

theorem run0_31Table : hardAll true 64 0 run0_31Hard = true := by decide +kernel

theorem run0_31Codes : codes true 64 0 run0_31Cuts = true := by decide +kernel

end AsIf.Digamma
