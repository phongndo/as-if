import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run4. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run4_18Hard : List Nat := [5115098]

def run4_18Cuts : Marks := [([(1, .cols (.cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell))) (.cols (.cols (.cols (.cols (.cols (.cols .cell (.cols (.cols .cell (.cols
  (.cols .cell .cell) .cell)) .cell)) .cell) (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols (.cols .cell .cell) (.cols (.cols
  (.cols .cell .cell) .cell) (.cols .cell (.cols .cell .cell)))) (.cols (.cols (.cols .cell (.cols .cell .gone)) (.cols .gone (.cols .cell .cell)))
  (.cols (.cols .cell .cell) (.cols .cell .cell))))))) (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols (.cols
  (.cols .cell .cell) .cell) .cell)) .cell) (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell .cell) .cell))) (.cols (.cols (.cols .cell .cell)
  (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell))) (.cols (.cols .cell .cell) (.cols .cell (.cols (.cols (.cols .cell .cell)
  .cell) .cell)))))], [(4588349, 1030052315, 0), (4588598, 1027511760, 0), (4588961, 1023794241, 0), (4589788, 980136274, 0), (4589810, 944662984, 0),
  (4589811, 925986926, 0), (4589812, 3085657128, 0), (4589813, 3096174691, 0), (4589814, 3101485054, 0), (4589821, 3116697881, 0), (4589823,
  3119353342, 0), (4589829, 3123941145, 0), (4589832, 3125932950, 0), (4589842, 3130761807, 0), (4590439, 3167188253, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))) (.cols (.cols (.cols .cell .cell) (.cols (.cols (.cols .cell .cell) .cell)
  .cell)) (.cols (.cols (.cols (.cols (.cols (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)) .cell) .cell) (.cols (.cols (.cols (.cols
  .cell .cell) .cell) .cell) (.cols (.cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))) (.cols (.cols .cell (.cols (.cols .cell
  .cell) .cell)) (.cols (.cols (.cols .cell .cell) .gone) (.cols (.cols .gone .cell) (.cols .cell .cell))))) (.cols (.cols (.cols (.cols .cell (.cols
  .cell .cell)) .cell) (.cols .cell .cell)) (.cols .cell .cell))))) (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) (.cols
  .cell .cell)) (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell))) (.cols (.cols .cell .cell) (.cols .cell .cell)))))], [(5113005,
  1034258710, 0), (5114757, 1012536134, 0), (5114991, 998834960, 0), (5114992, 998751058, 0), (5115059, 986164504, 0), (5115061, 985492714, 0),
  (5115096, 950006425, 0), (5115097, 941346607, 0), (5115099, 3089915500, 0), (5115100, 3098032897, 0), (5115105, 3113262714, 0), (5115119,
  3126323615, 0), (5115558, 3163807090, 0), (5115862, 3170241304, 0)]),
  ([(1, .cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols (.cols (.cols .cell (.cols .cell
  (.cols .cell .cell))) .cell) .cell)))))))], [(5636503, 1041743283, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) .cell)], [(6164167, 1029530796, 0), (6164298, 1028145230, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)))], []),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))))], [(7210096, 1046895392, 0), (7210109,
  1046862144, 0), (7210695, 1045357983, 0), (7212930, 1038853092, 0)]),
  ([], []),
  ([], [])]

theorem run4_18Sweep : Plane.slim ⟨100, 612, 246, 134, 10, 19, 752, byParts⟩ 4 12 33 10 9 4 4096 0 4 0 16 393215 397311 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12)] [(12, 1)] run4_18Hard run4_18Cuts 8 16 = true := by decide +kernel

theorem run4_18Table : hardAll true 68 0 run4_18Hard = true := by decide +kernel

theorem run4_18Codes : codes true 68 0 run4_18Cuts = true := by decide +kernel

def run4_19Hard : List Nat := []

def run4_19Cuts : Marks := [([], []),
  ([(1, .cols .cell .cell)], []),
  ([], [(1447216, 3200910952, 0)]),
  ([(1, .cols .cell .cell)], []),
  ([(1, .cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell) .cell)], []),
  ([(1, .cols (.cols .cell .cell) .cell)], [(3019912, 3195597063, 0), (3022407, 3199239562, 0)]),
  ([(1, .cols (.cols .cell .cell) (.cols (.cols (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))) .cell) .cell))], [(3543103, 3189717188,
  0)]),
  ([(1, .cols (.cols (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell) (.cols .cell .cell)) (.cols .cell .cell))], [(4067483, 3186602538,
  0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) (.cols (.cols .cell .cell) .cell))], [(4594156, 3190860822, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols .cell (.cols .cell .cell)))], [(5115940,
  3171394993, 0), (5117862, 3185663716, 0), (5119658, 3191608556, 0), (5119957, 3192442527, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell .cell) (.cols .cell (.cols .cell
  (.cols (.cols .cell .cell) .cell))))) (.cols (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell (.cols .cell (.cols .cell .cell)))) (.cols (.cols
  (.cols .gone (.cols .gone .cell)) (.cols (.cols .cell .cell) (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell))))
  (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) .cell))) (.cols (.cols .cell .cell) (.cols .cell (.cols (.cols .cell .cell)
  .cell))))) (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell)) (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell
  .cell)) .cell) (.cols .cell (.cols (.cols .cell .cell) .cell)))) (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols .cell (.cols .cell .cell)))
  .cell))) (.cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell))))], [(5640288, 989243519, 0), (5640324, 972003784, 0), (5640325, 970643535,
  0), (5640332, 957552717, 0), (5640334, 947920969, 0), (5640335, 934567653, 0), (5640336, 3080176747, 0), (5640337, 3094475879, 0), (5640704,
  3161429023, 0), (5641880, 3179082527, 0), (5642765, 3184006591, 0)]),
  ([(1, .cols (.cols (.cols .cell (.cols (.cols .cell (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell)) (.cols (.cols .cell (.cols (.cols
  .cell .cell) .cell)) (.cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))) (.cols .cell (.cols .cell (.cols .cell .cell))))))) (.cols
  (.cols (.cols (.cols (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell (.cols (.cols .cell .cell) (.cols .cell
  .cell))) (.cols (.cols .gone (.cols .gone .cell)) (.cols (.cols .cell .cell) .cell)))) (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols
  .cell (.cols .cell .cell))) .cell) (.cols .cell .cell))) (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell))) (.cols (.cols (.cols (.cols
  (.cols .cell .cell) .cell) .cell) .cell) .cell)) (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell .cell)))) (.cols (.cols .cell
  .cell) .cell))) (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell)))], [(6165036, 1017183027, 0), (6165336,
  1006363691, 0), (6165360, 1004304066, 0), (6165451, 994733496, 0), (6165472, 991123931, 0), (6165511, 976492923, 0), (6165518, 970275299, 0),
  (6165526, 951383740, 0), (6165527, 943845068, 0), (6165528, 919567509, 0), (6165529, 3087929395, 0), (6165531, 3102673075, 0), (6165657, 3148431195,
  0), (6165762, 3155800179, 0), (6165866, 3160289351, 0), (6166253, 3169776101, 0), (6166978, 3178239841, 0), (6168206, 3185541448, 0)])]

theorem run4_19Sweep : Plane.slim ⟨100, 612, 246, 134, 10, 19, 752, byParts⟩ 4 12 33 10 9 4 4096 0 4 0 16 397311 401407 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12)] [(12, 1)] run4_19Hard run4_19Cuts 0 12 = true := by decide +kernel

theorem run4_19Table : hardAll true 68 0 run4_19Hard = true := by decide +kernel

theorem run4_19Codes : codes true 68 0 run4_19Cuts = true := by decide +kernel

def run4_20Hard : List Nat := []

def run4_20Cuts : Marks := [([(1, .cols (.cols .cell (.cols .cell (.cols (.cols .cell .cell) (.cols (.cols (.cols (.cols .cell (.cols .cell (.cols (.cols (.cols .cell .cell)
  .cell) .cell))) (.cols (.cols .cell .cell) .cell)) (.cols (.cols (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols .cell .cell))
  (.cols (.cols (.cols .cell .cell) (.cols .cell (.cols (.cols .cell .cell) .cell))) (.cols (.cols (.cols .cell .cell) (.cols .cell (.cols .cell
  .gone))) (.cols (.cols .gone (.cols .cell .cell)) (.cols (.cols .cell .cell) (.cols .cell .cell))))))) (.cols (.cols (.cols (.cols (.cols (.cols
  .cell .cell) .cell) (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell)) (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols
  (.cols .cell .cell) .cell))))))) (.cols (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols .cell (.cols .cell .cell))))
  (.cols .cell .cell)) (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell)) (.cols (.cols .cell .cell) .cell)))], [(6689981, 1021751614, 0),
  (6690166, 1017760069, 0), (6690515, 1004140815, 0), (6690656, 980977516, 0), (6690674, 962972825, 0), (6690676, 957406522, 0), (6690677, 952945321,
  0), (6690678, 946844972, 0), (6690679, 931899631, 0), (6690680, 3083344282, 0), (6690681, 3095852880, 0), (6690684, 3108169182, 0), (6690717,
  3133643058, 0), (6690723, 3135731634, 0), (6690864, 3153413794, 0), (6691006, 3159961099, 0), (6691054, 3162058064, 0), (6691190, 3165255885, 0),
  (6691383, 3169485715, 0), (6692206, 3179268284, 0)]),
  ([(1, .cols (.cols .cell (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell) .cell)) (.cols (.cols (.cols .cell (.cols (.cols (.cols
  .cell .cell) (.cols (.cols .cell .cell) .cell)) (.cols .cell (.cols .cell (.cols .cell .cell))))) (.cols (.cols (.cols .cell (.cols (.cols .cell
  .cell) .cell)) (.cols (.cols (.cols .cell (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell))) (.cols (.cols .cell (.cols (.cols .cell
  .cell) (.cols .cell (.cols .cell .cell)))) (.cols (.cols (.cols (.cols .cell .gone) .gone) (.cols (.cols .cell .cell) .cell)) (.cols .cell (.cols
  .cell (.cols .cell .cell)))))) (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols (.cols .cell .cell) .cell)) (.cols (.cols (.cols
  .cell (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell .cell))))) (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)) (.cols
  (.cols (.cols .cell .cell) .cell) .cell)))) (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) (.cols (.cols .cell .cell)
  .cell))))], [(7214677, 1027192840, 0), (7215741, 990526116, 0), (7215784, 968308886, 0), (7215787, 963488450, 0), (7215789, 957861999, 0), (7215790,
  953796124, 0), (7215792, 934821627, 0), (7215793, 3080662905, 0), (7215794, 3095089032, 0), (7215795, 3100869620, 0), (7215803, 3118504944, 0),
  (7215806, 3121643933, 0), (7215808, 3123050893, 0), (7215867, 3142050579, 0), (7216104, 3159447552, 0), (7216665, 3172148317, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell (.cols .cell (.cols (.cols .cell .cell)
  .cell))) (.cols (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell .cell) (.cols (.cols (.cols .cell (.cols .cell .cell))
  (.cols (.cols .cell .cell) (.cols .cell .cell))) (.cols (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell .cell) .gone))
  (.cols (.cols (.cols .gone .cell) (.cols .cell .cell)) (.cols .cell (.cols .cell .cell)))) (.cols (.cols (.cols .cell .cell) (.cols (.cols .cell
  .cell) .cell)) (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell)))))) (.cols (.cols (.cols (.cols (.cols (.cols
  .cell .cell) .cell) (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell)) .cell) (.cols (.cols .cell .cell) (.cols .cell
  .cell))))))], [(7737942, 1039363940, 0), (7738783, 1034843705, 0), (7738986, 1033745309, 0), (7739026, 1033528538, 0), (7739845, 1026332144, 0),
  (7740112, 1023393049, 0), (7740143, 1022711230, 0), (7740751, 1000455092, 0), (7740849, 979901256, 0), (7740857, 974217017, 0), (7740861, 969670819,
  0), (7740869, 947129371, 0), (7740870, 931992756, 0), (7740871, 3083726841, 0), (7740872, 3096067444, 0), (7740874, 3105611936, 0), (7740875,
  3108454860, 0), (7740882, 3120264968, 0), (7741040, 3152422318, 0), (7741263, 3162858355, 0)]),
  ([(1, .cols .cell (.cols (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell))) (.cols (.cols .cell (.cols .cell
  .cell)) (.cols .cell (.cols (.cols .cell (.cols (.cols (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell)) .cell) (.cols .cell .cell)))
  .cell)))))], [(8262039, 1042398692, 0), (8265430, 1017491611, 0), (8265654, 1009961058, 0), (8265698, 1007993172, 0)])]

theorem run4_20Sweep : Plane.slim ⟨100, 612, 246, 134, 10, 19, 752, byParts⟩ 4 11 33 10 9 4 4096 0 4 0 16 397311 401407 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11)] [(12, 1)] run4_20Hard run4_20Cuts 12 16 = true := by decide +kernel

theorem run4_20Table : hardAll true 68 0 run4_20Hard = true := by decide +kernel

theorem run4_20Codes : codes true 68 0 run4_20Cuts = true := by decide +kernel

def run4_21Hard : List Nat := []

def run4_21Cuts : Marks := [([], [(403433, 3207850827, 1)]),
  ([], [(933235, 3211020061, 0)]),
  ([(2, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(1451306, 3205510539, 1)]),
  ([], []),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols .cell .cell)], [(2498602, 3201454501, 1)]),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell)], [(3548513, 3200322845, 1)]),
  ([(2, .cols .cell .cell)], [(4073638, 3200109687, 1)]),
  ([(1, .cols .cell .cell), (2, .cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell))], [(4599726, 3201379700, 1)]),
  ([(1, .cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)), (2, .cols (.cols .cell .cell) (.cols .cell .cell))], []),
  ([(2, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols .cell .cell), (2, .cols (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) .cell) (.cols .cell .cell))], []),
  ([(1, .cols .cell .cell), (2, .cols (.cols (.cols .cell (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell)))) (.cols (.cols .cell .cell)
  .cell)) (.cols .cell .cell))], [(6695239, 3192054540, 1), (6695741, 3193509037, 1), (6699954, 3201092219, 0)]),
  ([(1, .cols .cell .cell), (2, .cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell .cell))], [(7217604, 3180966901, 1),
  (7219663, 3190193389, 1), (7219989, 3191138608, 1), (7221304, 3194994711, 0), (7221440, 3195397540, 0)]),
  ([(1, .cols (.cols .cell .cell) (.cols .cell .cell)), (2, .cols (.cols (.cols (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell)) (.cols
  .cell (.cols .cell (.cols (.cols .cell .cell) .cell)))) (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell)) (.cols .cell .cell))],
  [(7742328, 3178848225, 1), (7749220, 3199944980, 0)]),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols
  .cell .cell)) (.cols (.cols .cell .cell) .cell)) (.cols (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols .cell (.cols (.cols .cell
  (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell (.cols .cell .cell)) (.cols .gone (.cols .gone .cell)))))) (.cols (.cols (.cols (.cols (.cols
  (.cols .cell .cell) (.cols .cell .cell)) .cell) (.cols .cell .cell)) (.cols (.cols .cell .cell) (.cols .cell .cell))) (.cols (.cols .cell .cell)
  .cell)))) (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell))) (.cols (.cols (.cols (.cols .cell (.cols .cell (.cols (.cols .cell (.cols
  .cell .cell)) .cell))) .cell) (.cols .cell .cell)) (.cols .cell (.cols .cell (.cols .cell .cell))))) (.cols (.cols (.cols .cell .cell) .cell) (.cols
  (.cols .cell .cell) .cell))) (.cols (.cols (.cols .cell .cell) .cell) .cell))], [(8265905, 971514466, 1), (8265913, 954437038, 1), (8265915,
  936455922, 1), (8265916, 3079493305, 1), (8265917, 3094736587, 1), (8265918, 3100809577, 1), (8265925, 3117286390, 1), (8265929, 3121796199, 1),
  (8265937, 3127540487, 1), (8265938, 3128258566, 1), (8265956, 3135068202, 1)])]

theorem run4_21Sweep : Plane.slim ⟨100, 612, 246, 134, 10, 19, 752, byParts⟩ 4 12 33 10 9 4 4096 0 4 0 16 401407 409599 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12)] [(12, 2)] run4_21Hard run4_21Cuts 0 16 = true := by decide +kernel

theorem run4_21Table : hardAll true 68 0 run4_21Hard = true := by decide +kernel

theorem run4_21Codes : codes true 68 0 run4_21Cuts = true := by decide +kernel

def run4_22Hard : List Nat := []

def run4_22Cuts : Marks := [([(4, .cols .cell .cell), (5, .cols (.cols (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)) .cell) .cell)], [(422061, 3218032937, 1)]),
  ([(5, .cols (.cols .cell (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell))) .cell)], [(941799, 3215472975, 3)]),
  ([], []),
  ([], [(1997531, 3217963354, 1)]),
  ([(4, .cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell)], [(2508229, 3210149700, 4)]),
  ([], [(3037109, 3213011928, 3)]),
  ([(3, .cols (.cols .cell .cell) .cell), (4, .cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)), (5, .cols .cell .cell)], [(3559083,
  3210498644, 4), (3565491, 3214461287, 2)]),
  ([(5, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell), (3, .cols .cell .cell), (5, .cols .cell .cell)], [(4616169, 3214752488, 2)]),
  ([], []),
  ([(3, .cols (.cols .cell .cell) .cell)], []),
  ([(2, .cols (.cols .cell .cell) .cell), (5, .cols .cell (.cols .cell .cell))], [(6179098, 3206067466, 4)]),
  ([(2, .cols .cell .cell), (5, .cols (.cols .cell (.cols (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell) .cell) .cell)) .cell)],
  []),
  ([(5, .cols (.cols .cell .cell) .cell)], [(7231575, 3208182360, 3), (7238246, 3213544669, 1), (7244435, 3216688662, 0)]),
  ([(2, .cols (.cols .cell .cell) .cell), (3, .cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))), (4, .cols (.cols .cell .cell)
  .cell), (5, .cols .cell .cell)], [(7750467, 3201905712, 4)]),
  ([(1, .cols .cell .cell), (2, .cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell), (4, .cols (.cols .cell .cell) .cell), (5, .cols .cell
  (.cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))) .cell))], [(8274184, 3199947667, 4), (8275436, 3201936103, 4)])]

theorem run4_22Sweep : Plane.slim ⟨100, 612, 246, 134, 10, 19, 752, byParts⟩ 4 12 33 10 9 4 4096 0 4 0 16 409599 430079 [(0, 4), (0, 5), (0, 6), (0,
  7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12)] [(12, 5)] run4_22Hard run4_22Cuts 0 16 = true := by decide +kernel

theorem run4_22Table : hardAll true 68 0 run4_22Hard = true := by decide +kernel

theorem run4_22Codes : codes true 68 0 run4_22Cuts = true := by decide +kernel

def run4_23Hard : List Nat := [4646633]

def run4_23Cuts : Marks := [([], []),
  ([(4, .cols .cell (.cols .cell (.cols .cell .cell)))], []),
  ([(3, .cols (.cols .cell .cell) .cell), (9, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([(4, .cols .cell .cell)], [(2037201, 3232447079, 0)]),
  ([(2, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([], [(3595861, 3227296997, 4), (3597757, 3228126330, 3)]),
  ([(3, .cols .cell (.cols .cell .cell))], [(4102976, 3220925597, 8)]),
  ([], []),
  ([(2, .cols .cell .cell)], [(5148932, 3218774651, 8)]),
  ([], [(5688220, 3224703524, 5)]),
  ([], [(6224266, 3229679882, 2)]),
  ([], [(6742795, 3226861145, 3)]),
  ([(2, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([(3, .cols .cell .cell), (7, .cols .cell .cell)], []),
  ([], [])]

theorem run4_23Sweep : Plane.slim ⟨100, 612, 246, 134, 10, 19, 752, byParts⟩ 4 12 33 10 9 4 4096 0 4 0 16 430079 466943 [(0, 9), (0, 10), (0, 11), (0,
  12)] [(12, 9)] run4_23Hard run4_23Cuts 0 16 = true := by decide +kernel

theorem run4_23Table : hardAll true 68 0 run4_23Hard = true := by decide +kernel

theorem run4_23Codes : codes true 68 0 run4_23Cuts = true := by decide +kernel

def run4_24Hard : List Nat := [2586285, 3110439, 6258273, 7289106]

def run4_24Cuts : Marks := [([], []),
  ([(9, .cols .cell (.cols .cell (.cols .cell .cell)))], [(991313, 3233560174, 10)]),
  ([], [(1531699, 3239586462, 7)]),
  ([], []),
  ([(9, .cols .cell (.cols .cell (.cols .cell .cell)))], [(2572142, 3236451131, 9)]),
  ([], [(3117197, 3245432400, 2)]),
  ([], []),
  ([(2, .cols .cell .cell)], []),
  ([(7, .cols .cell .cell)], []),
  ([], []),
  ([(1, .cols .cell .cell)], []),
  ([(1, .cols .cell .cell)], [(6234290, 3232683583, 10), (6243898, 3236696921, 8), (6246460, 3238024935, 7), (6262485, 3244888500, 3)]),
  ([(2, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([(1, .cols .cell .cell)], [(7817281, 3236748374, 8)]),
  ([], [])]

theorem run4_24Sweep : Plane.slim ⟨100, 612, 246, 134, 10, 19, 752, byParts⟩ 4 12 33 10 9 4 4096 0 4 0 16 466943 501759 [(0, 9), (0, 10), (0, 11), (0,
  12)] [(12, 6), (11, 5)] run4_24Hard run4_24Cuts 0 16 = true := by decide +kernel

theorem run4_24Table : hardAll true 68 0 run4_24Hard = true := by decide +kernel

theorem run4_24Codes : codes true 68 0 run4_24Cuts = true := by decide +kernel

def run4_25Hard : List Nat := []

def run4_25Cuts : Marks := [([], []),
  ([], [(1028012, 3249773210, 18)]),
  ([], []),
  ([], [(2085891, 3257786092, 10)]),
  ([], []),
  ([(14, .cols .cell .cell), (15, .cols .cell (.cols .cell .cell))], []),
  ([(8, .cols .cell (.cols .cell .cell))], [(3664069, 3265916590, 3)]),
  ([], []),
  ([], [(4713246, 3267205424, 2)]),
  ([(14, .cols .cell .cell)], []),
  ([], [(5758820, 3261972603, 8)]),
  ([], [(6280188, 3257692062, 11)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run4_25Sweep : Plane.slim ⟨100, 612, 246, 134, 10, 19, 752, byParts⟩ 4 11 33 10 9 4 4096 0 4 0 16 501759 520191 [(0, 7), (0, 8), (0, 9), (0,
  10), (0, 11)] [(11, 3), (10, 8), (9, 8)] run4_25Hard run4_25Cuts 0 16 = true := by decide +kernel

theorem run4_25Table : hardAll true 68 0 run4_25Hard = true := by decide +kernel

theorem run4_25Codes : codes true 68 0 run4_25Cuts = true := by decide +kernel

def run4_26Hard : List Nat := []

def run4_26Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(16, .cols .cell .cell)], []),
  ([(24, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run4_26Sweep : Plane.slim ⟨100, 612, 246, 134, 10, 19, 752, byParts⟩ 4 8 33 10 9 4 4096 0 4 0 16 520191 523807 [(0, 5), (0, 6), (0, 7), (0,
  8)] [(8, 8), (7, 8), (6, 8), (5, 1)] run4_26Hard run4_26Cuts 0 16 = true := by decide +kernel

theorem run4_26Table : hardAll true 68 0 run4_26Hard = true := by decide +kernel

theorem run4_26Codes : codes true 68 0 run4_26Cuts = true := by decide +kernel

def run4_27Hard : List Nat := []

def run4_27Cuts : Marks := [([], []),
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

theorem run4_27Sweep : Plane.slim ⟨100, 612, 246, 134, 10, 19, 752, byParts⟩ 4 5 33 10 9 4 4096 0 4 0 16 523807 524235 [(0, 2), (0, 3), (0, 4), (0,
  5)] [(5, 7), (4, 8), (3, 8), (2, 3)] run4_27Hard run4_27Cuts 0 16 = true := by decide +kernel

theorem run4_27Table : hardAll true 68 0 run4_27Hard = true := by decide +kernel

theorem run4_27Codes : codes true 68 0 run4_27Cuts = true := by decide +kernel

end AsIf.Digamma
