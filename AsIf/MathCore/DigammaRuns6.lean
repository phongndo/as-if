import AsIf.MathCore.DigammaCodes
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run1. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run1_25Hard : List Nat := []

def run1_25Cuts : Marks := [([], [(2222380, 1062290220, 7)]),
  ([], [])]

theorem run1_25Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 2179071 2285567 [(0, 13)] [(13, 13)]
  run1_25Hard run1_25Cuts 0 2 = true := by decide +kernel

theorem run1_25Table : hardAll true 65 0 run1_25Hard = true := by decide +kernel

theorem run1_25Codes : codes true 65 0 run1_25Cuts = true := by decide +kernel

def run1_26Hard : List Nat := []

def run1_26Cuts : Marks := [([], [(2293487, 1059534015, 12), (2390598, 1054419943, 0)]),
  ([], [(6540974, 1062156932, 5), (6555634, 1061570579, 3)])]

theorem run1_26Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 2285567 2392063 [(0, 13)] [(13, 13)]
  run1_26Hard run1_26Cuts 0 2 = true := by decide +kernel

theorem run1_26Table : hardAll true 65 0 run1_26Hard = true := by decide +kernel

theorem run1_26Codes : codes true 65 0 run1_26Cuts = true := by decide +kernel

def run1_27Hard : List Nat := []

def run1_27Cuts : Marks := [([(3, .cols .cell .cell), (4, .cols .cell .cell)], [(2393327, 1054200661, 11), (2395849, 1053997827, 11), (2408507, 1052977018, 9), (2411742,
  1052715371, 9), (2418669, 1052154046, 8), (2449630, 1049626434, 4), (2465308, 1048092202, 3)]),
  ([], [(6606259, 1059524225, 9), (6624452, 1058779752, 7)])]

theorem run1_27Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 2392063 2490367 [(0, 12), (0, 13)] [(13,
  12)] run1_27Hard run1_27Cuts 0 2 = true := by decide +kernel

theorem run1_27Table : hardAll true 65 0 run1_27Hard = true := by decide +kernel

theorem run1_27Codes : codes true 65 0 run1_27Cuts = true := by decide +kernel

def run1_28Hard : List Nat := []

def run1_28Cuts : Marks := [([(1, .cols (.cols .cell .cell) .cell), (2, .cols .cell (.cols (.cols .cell (.cols .cell (.cols .cell (.cols (.cols .cell (.cols .cell .cell))
  .cell)))) .cell)), (4, .cols (.cols .cell .cell) .cell), (5, .cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell))], [(2495550, 1043055239,
  6), (2505761, 1041338352, 5), (2527105, 1035255439, 2), (2530045, 1034252842, 2), (2541367, 1028955924, 0), (2547416, 1024795599, 0)]),
  ([], [(6713855, 1053109828, 3), (6716477, 1052885557, 3), (6718095, 1052747014, 2), (6718344, 1052725682, 2), (6738599, 1050981274, 0)])]

theorem run1_28Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 2490367 2547711 [(0, 5), (0, 6), (0, 7), (0,
  8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13)] [(13, 7)] run1_28Hard run1_28Cuts 0 2 = true := by decide +kernel

theorem run1_28Table : hardAll true 65 0 run1_28Hard = true := by decide +kernel

theorem run1_28Codes : codes true 65 0 run1_28Cuts = true := by decide +kernel

def run1_29Hard : List Nat := []

def run1_29Cuts : Marks := [([(1, .cols (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell)) (.cols .cell (.cols .cell .cell)))], [(2548334, 1024163035,
  0), (2550088, 1022496885, 0), (2550573, 1021827594, 0), (2550579, 1021819312, 0), (2551301, 1020822633, 0), (2554330, 1016636967, 0), (2554554,
  1016327151, 0), (2555900, 1013907807, 0)]),
  ([], [])]

theorem run1_29Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 2547711 2555903 [(0, 9), (0, 10), (0, 11),
  (0, 13)] [(13, 1)] run1_29Hard run1_29Cuts 0 2 = true := by decide +kernel

theorem run1_29Table : hardAll true 65 0 run1_29Hard = true := by decide +kernel

theorem run1_29Codes : codes true 65 0 run1_29Cuts = true := by decide +kernel

def run1_30Hard : List Nat := [2561549]

def run1_30Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)))
  (.cols (.cols .cell .cell) .cell))) (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) .cell) (.cols .cell .cell))
  (.cols .cell .cell)) (.cols (.cols (.cols .cell (.cols (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell)) (.cols .cell
  .cell))) (.cols (.cols .cell (.cols (.cols .cell .cell) (.cols .cell .cell))) (.cols (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell))
  (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols (.cols .cell (.cols .cell
  (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell))))))) (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell (.cols .cell .gone))
  .gone) .gone) (.cols .gone (.cols (.cols .gone (.cols .cell .cell)) (.cols .cell .cell)))) (.cols (.cols (.cols .cell (.cols .cell (.cols .cell
  .cell))) (.cols (.cols .cell .cell) .cell)) (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))))) (.cols (.cols (.cols (.cols (.cols .cell
  .cell) .cell) .cell) .cell) (.cols (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))) .cell))) (.cols (.cols (.cols .cell .cell) .cell)
  (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell)))) (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols (.cols (.cols
  .cell .cell) .cell) .cell) .cell))))) (.cols (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell (.cols
  .cell .cell)) .cell)) (.cols (.cols .cell .cell) (.cols .cell .cell))) (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell
  .cell)))))], [(2556666, 1011786734, 0), (2557656, 1009044062, 0), (2557981, 1008143362, 0), (2558034, 1007996463, 0), (2558925, 1004419533, 0),
  (2559819, 999459999, 0), (2560186, 996602288, 0), (2560617, 991817522, 0), (2560898, 987538987, 0), (2560987, 985562312, 0), (2561174, 981350374,
  0), (2561200, 980195305, 0), (2561298, 975841431, 0), (2561342, 973886554, 0), (2561348, 973619975, 0), (2561374, 971851059, 0), (2561386,
  970784727, 0), (2561415, 968207726, 0), (2561422, 967585684, 0), (2561430, 966874777, 0), (2561447, 965364090, 0), (2561476, 960884081, 0),
  (2561488, 958751292, 0), (2561489, 958573560, 0), (2561495, 957507160, 0), (2561503, 955869262, 0), (2561504, 955513794, 0), (2561507, 954447385,
  0), (2561510, 953380976, 0), (2561527, 946763201, 0), (2561533, 942497510, 0), (2561535, 941075609, 0), (2561537, 939653708, 0), (2561538,
  938361416, 0), (2561539, 936939512, 0), (2561540, 935517608, 0), (2561541, 934095702, 0), (2561542, 932673796, 0), (2561543, 931251889, 0),
  (2561544, 928524475, 0), (2561545, 925680658, 0), (2561546, 922836839, 0), (2561547, 917239158, 0), (2561548, 908744755, 0), (2561550, 3056651599,
  0), (2561551, 3064934413, 0), (2561552, 3070426299, 0), (2561553, 3073270129, 0), (2561554, 3076113960, 0), (2561555, 3078788465, 0), (2561556,
  3080210382, 0), (2561557, 3081632300, 0), (2561558, 3083054219, 0), (2561559, 3084476139, 0), (2561560, 3085898059, 0), (2561561, 3087163862, 0),
  (2561562, 3087874823, 0), (2561570, 3093562526, 0), (2561578, 3097323303, 0), (2561580, 3098034272, 0), (2561586, 3100167180, 0), (2561612,
  3106597414, 0), (2561616, 3107308397, 0), (2561689, 3116228833, 0), (2561707, 3117828619, 0), (2561714, 3118450761, 0), (2561883, 3127016994, 0),
  (2562100, 3132806258, 0), (2562338, 3137717688, 0), (2563230, 3146680760, 0), (2563929, 3150567685, 0), (2563998, 3150951457, 0)])]

theorem run1_30Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 10 33 11 19 6 8192 9 3 0 2 2555903 2564095 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10)] [(13, 1)] run1_30Hard run1_30Cuts 0 1 = true := by decide +kernel

theorem run1_30Table : hardAll true 65 0 run1_30Hard = true := by decide +kernel

theorem run1_30Codes1 : codes true 65 0 (someMarks 0 36 run1_30Cuts) = true := by decide +kernel

theorem run1_30Codes2 : codes true 65 0 (someMarks 36 72 run1_30Cuts) = true := by decide +kernel

theorem run1_30Codes : codes true 65 0 run1_30Cuts = true := codes_whole (codes_join run1_30Codes1 run1_30Codes2) (by decide +kernel)

def run1_31Hard : List Nat := []

def run1_31Cuts : Marks := [([], [])]

theorem run1_31Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 2555903 2564095 [(0, 13)] [(13, 1)]
  run1_31Hard run1_31Cuts 1 2 = true := by decide +kernel

theorem run1_31Table : hardAll true 65 0 run1_31Hard = true := by decide +kernel

theorem run1_31Codes : codes true 65 0 run1_31Cuts = true := by decide +kernel

def run1_32Hard : List Nat := []

def run1_32Cuts : Marks := [([(1, .cols (.cols .cell .cell) .cell), (2, .cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))), (3, .cols (.cols .cell (.cols (.cols .cell
  .cell) .cell)) (.cols .cell .cell)), (4, .cols (.cols (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell)) (.cols .cell
  (.cols (.cols .cell (.cols .cell (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols .cell .cell)))) .cell))) (.cols (.cols (.cols .cell
  .cell) .cell) .cell))], [(2564317, 3152725897, 3), (2564427, 3153337846, 3), (2564687, 3154450517, 3), (2564785, 3154723168, 3), (2568511,
  3163802986, 3), (2569860, 3165684308, 3), (2572128, 3168850547, 3), (2576932, 3173232334, 2), (2581498, 3176434724, 1), (2584139, 3178290921, 1),
  (2586728, 3179697908, 1), (2587109, 3179832125, 1), (2590436, 3181005432, 0)]),
  ([(2, .cols .cell .cell), (3, .cols (.cols .cell .cell) .cell), (4, .cols .cell .cell)], [(6776872, 1046688726, 1), (6781419, 1045883255, 1),
  (6782598, 1045674052, 1), (6786874, 1044914082, 0), (6789122, 1044513770, 0)])]

theorem run1_32Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 2564095 2596863 [(0, 3), (0, 4), (0, 5), (0,
  7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13)] [(13, 4)] run1_32Hard run1_32Cuts 0 2 = true := by decide +kernel

theorem run1_32Table : hardAll true 65 0 run1_32Hard = true := by decide +kernel

theorem run1_32Codes : codes true 65 0 run1_32Cuts = true := by decide +kernel

def run1_33Hard : List Nat := []

def run1_33Cuts : Marks := [([(5, .cols (.cols .cell .cell) .cell), (6, .cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell))], [(2632197, 3191805185, 2), (2635095,
  3192330764, 2), (2646901, 3194482351, 0)]),
  ([(1, .cols (.cols .cell .cell) (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))), (2, .cols (.cols .cell (.cols .cell (.cols .cell
  (.cols .cell .cell)))) .cell), (5, .cols .cell .cell)], [(6797254, 1043061132, 6), (6801700, 1042263885, 5), (6805246, 1041626459, 5), (6811236,
  1040546501, 4), (6816577, 1038972843, 3), (6820188, 1037662397, 3), (6829950, 1034104445, 2), (6829977, 1034094572, 2), (6839995, 1029040325, 1),
  (6840079, 1028978489, 1), (6841319, 1028065267, 0), (6845175, 1025220588, 0), (6845903, 1024682693, 0), (6847072, 1023818405, 0)])]

theorem run1_33Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 2596863 2654207 [(0, 8), (0, 9), (0, 10),
  (0, 11), (0, 12), (0, 13)] [(13, 7)] run1_33Hard run1_33Cuts 0 2 = true := by decide +kernel

theorem run1_33Table : hardAll true 65 0 run1_33Hard = true := by decide +kernel

theorem run1_33Codes : codes true 65 0 run1_33Cuts = true := by decide +kernel

end AsIf.Digamma
