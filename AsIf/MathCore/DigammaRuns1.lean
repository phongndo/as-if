import AsIf.MathCore.DigammaCodes
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades runH. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def runH_0Hard : List Nat := []

def runH_0Cuts : Marks := [([(1, .cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell .cell) .cell)), (2, .cols (.cols .cell .cell) (.cols .cell .cell)),
  (3, .cols (.cols .cell .cell) (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols (.cols .cell .cell) .cell)))], [(8404953, 1021549879,
  2), (8411951, 1019548806, 1), (8414530, 1018811316, 1), (8414742, 1018750693, 1), (8420318, 1017156131, 1), (8420806, 1017016576, 1), (8430210,
  1013632738, 0), (8436388, 1010098844, 0), (8437726, 1009333466, 0)])]

theorem runH_0Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 12 33 10 30 6 16384 9 3 0 0 8388608 8437760 [(0, 9), (0, 10), (0, 11),
  (0, 12)] [(14, 3)] runH_0Hard runH_0Cuts 0 1 = true := by decide +kernel

theorem runH_0Table : hardAll true 63 8388608 runH_0Hard = true := by decide +kernel

theorem runH_0Codes : codes true 63 8388608 runH_0Cuts = true := by decide +kernel

def runH_1Hard : List Nat := []

def runH_1Cuts : Marks := [([(1, .cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols
  (.cols .cell .cell) (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))))))], [(8440021, 1008020630, 0), (8441156, 1007371352, 0),
  (8441429, 1007215181, 0), (8444097, 1004744872, 0), (8445590, 1003036657, 0), (8445835, 1002756338, 0), (8448539, 999662486, 0), (8450306,
  997037012, 0), (8453292, 990203670, 0), (8453796, 988244788, 0)])]

theorem runH_1Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 11 33 10 30 6 16384 9 3 0 0 8437760 8454144 [(0, 7), (0, 8), (0, 9), (0,
  10), (0, 11)] [(14, 1)] runH_1Hard runH_1Cuts 0 1 = true := by decide +kernel

theorem runH_1Table : hardAll true 63 8388608 runH_1Hard = true := by decide +kernel

theorem runH_1Codes : codes true 63 8388608 runH_1Cuts = true := by decide +kernel

def runH_2Hard : List Nat := [8457028, 8457100]

def runH_2Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.cols .cell .cell) (.cols (.cols (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell
  .cell) .cell)) (.cols .cell (.cols .cell .cell)))) (.cols (.cols (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) .cell)
  (.cols .cell (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell)))) (.cols (.cols (.cols .cell .cell) (.cols
  (.cols .cell (.cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell)))) (.cols (.cols .cell .cell) .cell))) (.cols (.cols (.cols (.cols .cell
  .cell) .cell) (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols (.cols (.cols
  .cell .cell) (.cols .cell .cell)) .cell))))) (.cols (.cols (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .gone) .gone) (.cols (.cols
  (.cols .gone (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell)) (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) (.cols
  .cell .cell)))) (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell)))))) (.cols (.cols (.cols (.cols (.cols
  (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell)) (.cols .cell (.cols .cell (.cols .cell (.cols (.cols .cell (.cols .cell .cell))
  .cell))))) (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell .cell))) (.cols (.cols .cell (.cols (.cols .cell (.cols .cell (.cols
  .cell .cell))) .cell)) (.cols (.cols (.cols .cell .cell) .cell) .cell))) (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols .cell .cell)) (.cols
  .cell .cell)))))) (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) (.cols .cell .cell))) (.cols (.cols .cell .cell)
  .cell)) (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)) (.cols .cell .cell)))
  (.cols (.cols .cell .cell) .cell)))) (.cols (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell))) (.cols (.cols
  .cell .cell) .cell)))], [(8454955, 982939994, 0), (8455102, 982267165, 0), (8455201, 981814033, 0), (8455286, 981382826, 0), (8455320, 981071585,
  0), (8455397, 980366713, 0), (8455507, 979359751, 0), (8455582, 978673187, 0), (8455706, 977538064, 0), (8456244, 972147637, 0), (8456257,
  971909626, 0), (8456281, 971470220, 0), (8456292, 971268827, 0), (8456405, 969199960, 0), (8456599, 965648093, 0), (8456738, 961516471, 0),
  (8456989, 948349735, 0), (8457041, 941170352, 0), (8457053, 939301339, 0), (8457059, 937543705, 0), (8457065, 935786070, 0), (8457071, 934028434,
  0), (8457080, 931391982, 0), (8457081, 931062597, 0), (8457093, 924032055, 0), (8457095, 922860298, 0), (8457096, 921801958, 0), (8457097,
  920630201, 0), (8457098, 919458444, 0), (8457099, 918286687, 0), (8457101, 915943172, 0), (8457102, 914771415, 0), (8457103, 912841044, 0),
  (8457104, 910497530, 0), (8457105, 908154015, 0), (8457106, 905651337, 0), (8457107, 900964308, 0), (8457108, 894973503, 0), (8457109, 882006441,
  0), (8457110, 3029055787, 0), (8457111, 3042240000, 0), (8457112, 3048339381, 0), (8457113, 3053026410, 0), (8457114, 3055583376, 0), (8457115,
  3057926891, 0), (8457116, 3060270405, 0), (8457117, 3062227920, 0), (8457118, 3063399677, 0), (8457119, 3064571435, 0), (8457120, 3065743192, 0),
  (8457121, 3066914950, 0), (8457122, 3068086707, 0), (8457123, 3069258464, 0), (8457126, 3071502132, 0), (8457130, 3073845647, 0), (8457134,
  3076189163, 0), (8457135, 3076775041, 0), (8457142, 3079747665, 0), (8457151, 3082384119, 0), (8457184, 3089529434, 0), (8457209, 3093191178, 0),
  (8457230, 3095831698, 0), (8457244, 3096856988, 0), (8457262, 3098175216, 0), (8457287, 3100006090, 0), (8457377, 3105191101, 0), (8457426,
  3106985359, 0), (8457484, 3109109177, 0), (8457526, 3110647115, 0), (8457733, 3115200265, 0), (8457788, 3116207251, 0), (8458068, 3120947955, 0),
  (8458230, 3122430978, 0), (8458428, 3124243563, 0), (8458644, 3126220934, 0), (8458872, 3128308165, 0), (8459066, 3129517464, 0), (8459256,
  3130387147, 0), (8459433, 3131197328, 0), (8459538, 3131677943, 0), (8460694, 3136969333, 0), (8460968, 3137781461, 0), (8461570, 3139159255, 0),
  (8461981, 3140099913, 0), (8462629, 3141583002, 0), (8464151, 3145066475, 0), (8466229, 3147775294, 0), (8467316, 3149019277, 0), (8467716,
  3149477047, 0), (8468766, 3150678706, 0), (8468811, 3150730207, 0)])]

theorem runH_2Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 11 33 10 30 6 16384 9 3 0 0 8454144 8470528 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11)] [(14, 1)] runH_2Hard runH_2Cuts 0 1 = true := by decide +kernel

theorem runH_2Table : hardAll true 63 8388608 runH_2Hard = true := by decide +kernel

theorem runH_2Codes1 : codes true 63 8388608 (someMarks 0 31 runH_2Cuts) = true := by decide +kernel

theorem runH_2Codes2 : codes true 63 8388608 (someMarks 31 62 runH_2Cuts) = true := by decide +kernel

theorem runH_2Codes3 : codes true 63 8388608 (someMarks 62 91 runH_2Cuts) = true := by decide +kernel

theorem runH_2Codes : codes true 63 8388608 runH_2Cuts = true := codes_whole (codes_join (codes_join runH_2Codes1 runH_2Codes2) runH_2Codes3) (by decide +kernel)

def runH_3Hard : List Nat := []

def runH_3Cuts : Marks := [([(1, .cols .cell (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell (.cols .cell .cell)) .cell))), (2, .cols (.cols (.cols (.cols .cell
  .cell) .cell) (.cols .cell .cell)) (.cols .cell .cell)), (3, .cols (.cols (.cols (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell)))
  (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell)) (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))))))],
  [(8472338, 3154441678, 2), (8472794, 3154702622, 2), (8476552, 3156853185, 2), (8480120, 3158895109, 2), (8482072, 3160012254, 2), (8482843,
  3160453510, 2), (8492105, 3164129939, 1), (8494645, 3164856887, 1), (8509329, 3169059954, 0), (8511828, 3169775344, 0), (8512273, 3169902736, 0),
  (8513225, 3170175274, 0)])]

theorem runH_3Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 13 33 10 30 6 16384 9 3 0 0 8470528 8519680 [(0, 7), (0, 8), (0, 9), (0,
  10), (0, 11), (0, 12), (0, 13)] [(14, 3)] runH_3Hard runH_3Cuts 0 1 = true := by decide +kernel

theorem runH_3Table : hardAll true 63 8388608 runH_3Hard = true := by decide +kernel

theorem runH_3Codes : codes true 63 8388608 runH_3Cuts = true := by decide +kernel

def runH_4Hard : List Nat := []

def runH_4Cuts : Marks := [([(1, .cell), (2, .cell), (3, .cols .cell .cell), (4, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell), (5, .cell), (6, .cell), (7, .cols
  (.cols (.cols .cell .cell) .cell) .cell)], [(8520036, 3171509532, 6), (8562958, 3177656267, 4)])]

theorem runH_4Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 8519680 8634368 [(0, 10), (0, 11), (0, 12),
  (0, 13), (0, 14)] [(14, 7)] runH_4Hard runH_4Cuts 0 1 = true := by decide +kernel

theorem runH_4Table : hardAll true 63 8388608 runH_4Hard = true := by decide +kernel

theorem runH_4Codes : codes true 63 8388608 runH_4Cuts = true := by decide +kernel

def runH_5Hard : List Nat := []

def runH_5Cuts : Marks := [([(1, .cell), (2, .cell), (3, .cell), (4, .cols .cell .cell), (5, .cols (.cols .cell .cell) .cell), (6, .cell), (7, .cell), (8, .cell)], [(8644946,
  3184347289, 7), (8651457, 3184814561, 6), (8660168, 3185439841, 6), (8706564, 3188221863, 3), (8727937, 3188990287, 2), (8738310, 3189363412, 1),
  (8742140, 3189501213, 1)])]

theorem runH_5Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 8634368 8765440 [(0, 12), (0, 13), (0, 14)]
  [(14, 8)] runH_5Hard runH_5Cuts 0 1 = true := by decide +kernel

theorem runH_5Table : hardAll true 63 8388608 runH_5Hard = true := by decide +kernel

theorem runH_5Codes : codes true 63 8388608 runH_5Cuts = true := by decide +kernel

def runH_6Hard : List Nat := []

def runH_6Cuts : Marks := [([(1, .cell), (2, .cell), (3, .cell), (4, .cell), (5, .cell), (6, .cols .cell .cell), (7, .cell), (8, .cell), (9, .cell)], [(8795600, 3191426527, 7),
  (8816174, 3192168467, 5), (8821802, 3192371524, 5), (8829591, 3192652625, 5), (8832480, 3192756908, 4), (8841916, 3193097602, 4)])]

theorem runH_6Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 8765440 8912896 [(0, 13), (0, 14)] [(14, 9)]
  runH_6Hard runH_6Cuts 0 1 = true := by decide +kernel

theorem runH_6Table : hardAll true 63 8388608 runH_6Hard = true := by decide +kernel

theorem runH_6Codes : codes true 63 8388608 runH_6Cuts = true := by decide +kernel

def runH_7Hard : List Nat := []

def runH_7Cuts : Marks := [([(1, .cell), (2, .cell), (3, .cell), (4, .cell), (5, .cell), (6, .cell), (7, .cell), (8, .cell), (9, .cell)], [(8913542, 3195688112, 8), (8967900,
  3196859681, 5), (8994879, 3197349936, 3), (9027690, 3197947099, 1)])]

theorem runH_7Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 8912896 9060352 [(0, 14)] [(14, 9)]
  runH_7Hard runH_7Cuts 0 1 = true := by decide +kernel

theorem runH_7Table : hardAll true 63 8388608 runH_7Hard = true := by decide +kernel

theorem runH_7Codes : codes true 63 8388608 runH_7Cuts = true := by decide +kernel

def runH_8Hard : List Nat := []

def runH_8Cuts : Marks := [([(1, .cell), (3, .cell), (4, .cell), (5, .cell), (6, .cell), (7, .cell), (10, .cell)], [(9195336, 3201016095, 1)])]

theorem runH_8Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 9060352 9224192 [(0, 14)] [(14, 10)]
  runH_8Hard runH_8Cuts 0 1 = true := by decide +kernel

theorem runH_8Table : hardAll true 63 8388608 runH_8Hard = true := by decide +kernel

theorem runH_8Codes : codes true 63 8388608 runH_8Cuts = true := by decide +kernel

def runH_9Hard : List Nat := []

def runH_9Cuts : Marks := [([(1, .cols .cell .cell), (5, .cols .cell .cell), (7, .cell), (8, .cell), (10, .cell)], [(9292615, 3202812487, 6), (9322867, 3203373749, 4),
  (9334257, 3203585405, 4), (9337292, 3203641834, 4)])]

theorem runH_9Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 9224192 9404416 [(0, 13), (0, 14)] [(14,
  11)] runH_9Hard runH_9Cuts 0 1 = true := by decide +kernel

theorem runH_9Table : hardAll true 63 8388608 runH_9Hard = true := by decide +kernel

theorem runH_9Codes : codes true 63 8388608 runH_9Cuts = true := by decide +kernel

def runH_10Hard : List Nat := []

def runH_10Cuts : Marks := [([(2, .cell), (5, .cell), (8, .cell), (9, .cell), (10, .cell)], [])]

theorem runH_10Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 9404416 9584640 [(0, 14)] [(14, 11)]
  runH_10Hard runH_10Cuts 0 1 = true := by decide +kernel

theorem runH_10Table : hardAll true 63 8388608 runH_10Hard = true := by decide +kernel

theorem runH_10Codes : codes true 63 8388608 runH_10Cuts = true := by decide +kernel

def runH_11Hard : List Nat := []

def runH_11Cuts : Marks := [([(1, .cell), (2, .cell), (3, .cell), (5, .cell), (6, .cell), (7, .cell), (8, .cell)], [(9596821, 3206484949, 9), (9602602, 3206539964, 8), (9643529,
  3206930367, 6), (9675813, 3207239477, 4), (9682842, 3207306916, 4), (9714027, 3207606726, 2)])]

theorem runH_11Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 9584640 9748480 [(0, 14)] [(14, 10)]
  runH_11Hard runH_11Cuts 0 1 = true := by decide +kernel

theorem runH_11Table : hardAll true 63 8388608 runH_11Hard = true := by decide +kernel

theorem runH_11Codes : codes true 63 8388608 runH_11Cuts = true := by decide +kernel

def runH_12Hard : List Nat := []

def runH_12Cuts : Marks := [([], [(9786202, 3208304532, 11), (9797497, 3208414248, 11), (9799911, 3208437714, 10), (9811916, 3208554514, 10), (9815643, 3208590808, 9), (9891042,
  3209328492, 5), (9911864, 3209533394, 4), (9948096, 3209891206, 1), (9970490, 3210113180, 0)])]

theorem runH_12Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 9748480 9977856 [(0, 14)] [(14, 14)]
  runH_12Hard runH_12Cuts 0 1 = true := by decide +kernel

theorem runH_12Table : hardAll true 63 8388608 runH_12Hard = true := by decide +kernel

theorem runH_12Codes : codes true 63 8388608 runH_12Cuts = true := by decide +kernel

def runH_13Hard : List Nat := []

def runH_13Cuts : Marks := [([(2, .cell), (8, .cell), (11, .cell)], [(10031710, 3210723302, 8), (10073976, 3211147433, 6)])]

theorem runH_13Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 9977856 10174464 [(0, 14)] [(14, 12)]
  runH_13Hard runH_13Cuts 0 1 = true := by decide +kernel

theorem runH_13Table : hardAll true 63 8388608 runH_13Hard = true := by decide +kernel

theorem runH_13Codes : codes true 63 8388608 runH_13Cuts = true := by decide +kernel

def runH_14Hard : List Nat := []

def runH_14Cuts : Marks := [([(2, .cell), (4, .cell), (7, .cols .cell (.cols .cell .cell))], [(10234972, 3212786203, 7)])]

theorem runH_14Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 10174464 10354688 [(0, 12), (0, 13), (0,
  14)] [(14, 11)] runH_14Hard runH_14Cuts 0 1 = true := by decide +kernel

theorem runH_14Table : hardAll true 63 8388608 runH_14Hard = true := by decide +kernel

theorem runH_14Codes : codes true 63 8388608 runH_14Cuts = true := by decide +kernel

def runH_15Hard : List Nat := []

def runH_15Cuts : Marks := [([(4, .cell), (7, .cell), (9, .cell), (12, .cell)], [(10380374, 3213568713, 10), (10539460, 3214417919, 0)])]

theorem runH_15Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 10354688 10551296 [(0, 14)] [(14, 12)]
  runH_15Hard runH_15Cuts 0 1 = true := by decide +kernel

theorem runH_15Table : hardAll true 63 8388608 runH_15Hard = true := by decide +kernel

theorem runH_15Codes : codes true 63 8388608 runH_15Cuts = true := by decide +kernel

def runH_16Hard : List Nat := []

def runH_16Cuts : Marks := [([(13, .cell)], [(10580491, 3214640747, 11), (10761840, 3215645912, 0)])]

theorem runH_16Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 10551296 10764288 [(0, 14)] [(14, 13)]
  runH_16Hard runH_16Cuts 0 1 = true := by decide +kernel

theorem runH_16Table : hardAll true 63 8388608 runH_16Hard = true := by decide +kernel

theorem runH_16Codes : codes true 63 8388608 runH_16Cuts = true := by decide +kernel

def runH_17Hard : List Nat := []

def runH_17Cuts : Marks := [([], [(10806897, 3215901095, 11), (10840949, 3216095472, 9)])]

theorem runH_17Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 10764288 10993664 [(0, 14)] [(14, 14)]
  runH_17Hard runH_17Cuts 0 1 = true := by decide +kernel

theorem runH_17Table : hardAll true 63 8388608 runH_17Hard = true := by decide +kernel

theorem runH_17Codes : codes true 63 8388608 runH_17Cuts = true := by decide +kernel

def runH_18Hard : List Nat := []

def runH_18Cuts : Marks := [([], [(11140178, 3217864662, 5), (11148626, 3217916324, 4), (11183489, 3218130590, 2)])]

theorem runH_18Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 10993664 11223040 [(0, 14)] [(14, 14)]
  runH_18Hard runH_18Cuts 0 1 = true := by decide +kernel

theorem runH_18Table : hardAll true 63 8388608 runH_18Hard = true := by decide +kernel

theorem runH_18Codes : codes true 63 8388608 runH_18Cuts = true := by decide +kernel

def runH_19Hard : List Nat := []

def runH_19Cuts : Marks := [([], [(11368369, 3219297082, 5), (11436024, 3219737464, 1)])]

theorem runH_19Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 11223040 11452416 [(0, 14)] [(14, 14)]
  runH_19Hard runH_19Cuts 0 1 = true := by decide +kernel

theorem runH_19Table : hardAll true 63 8388608 runH_19Hard = true := by decide +kernel

theorem runH_19Codes : codes true 63 8388608 runH_19Cuts = true := by decide +kernel

def runH_20Hard : List Nat := []

def runH_20Cuts : Marks := [([(1, .cell), (2, .cell), (5, .cell), (8, .cell), (11, .cell)], [(11463005, 3219915233, 10), (11496990, 3220140936, 8), (11538262, 3220417776, 5),
  (11568755, 3220624288, 3)])]

theorem runH_20Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 11452416 11632640 [(0, 14)] [(14, 11)]
  runH_20Hard runH_20Cuts 0 1 = true := by decide +kernel

theorem runH_20Table : hardAll true 63 8388608 runH_20Hard = true := by decide +kernel

theorem runH_20Codes : codes true 63 8388608 runH_20Cuts = true := by decide +kernel

end AsIf.Digamma
