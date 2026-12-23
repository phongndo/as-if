import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run5. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run5_11Hard : List Nat := [464956]

def run5_11Cuts : Marks := [([(1, .cols (.cols (.cols .cell .cell) .cell) .cell)], []),
  ([(1, .cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell .cell))], [(465168, 3188116449, 0), (465505, 3190134440, 0), (466845,
  3197206225, 0)]),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) .cell) (.cols .cell .cell))], []),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell))], [(1252349, 3186324241, 0), (1253286,
  3192779502, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell))))
  (.cols (.cols (.cols (.cols (.cols .cell .gone) (.cols .cell .cell)) (.cols (.cols .cell .cell) (.cols .cell .cell))) (.cols (.cols .cell .cell)
  .cell)) (.cols .cell .cell))) (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell)) (.cols (.cols .cell .cell) (.cols .cell (.cols (.cols
  .cell .cell) .cell)))) (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell (.cols .cell .cell)))], [(1513498, 973501858, 0), (1513502, 958911610,
  0), (1513504, 3079242762, 0), (1513513, 3126098403, 0), (1513531, 3139256159, 0), (1513839, 3170067543, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols .cell .cell) (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols (.cols (.cols (.cols .cell (.cols .cell
  (.cols (.cols (.cols .cell .cell) .cell) .cell))) (.cols .cell (.cols .cell (.cols .cell .cell)))) (.cols (.cols (.cols (.cols (.cols .cell (.cols
  .cell .cell)) (.cols (.cols .gone .cell) (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell))
  (.cols (.cols .cell .cell) .cell))) (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell)) (.cols .cell
  (.cols .cell (.cols (.cols .cell .cell) .cell)))))) (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) .cell) (.cols .cell
  .cell))) (.cols (.cols .cell .cell) (.cols .cell .cell)))], [(1775938, 951085863, 0), (1775939, 3064063942, 0), (1775946, 3122954478, 0), (1775952,
  3130538330, 0), (1775955, 3132831469, 0), (1776484, 3175619928, 0)]),
  ([(1, .cols (.cols (.cols .cell (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell)))) (.cols (.cols (.cols .cell (.cols (.cols .cell (.cols
  .cell (.cols .cell (.cols (.cols .cell .gone) (.cols .gone .cell))))) (.cols (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols
  .cell .cell)) (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell)))) (.cols (.cols (.cols
  .cell .cell) (.cols .cell .cell)) (.cols .cell .cell))) (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)))) (.cols (.cols (.cols .cell
  .cell) .cell) (.cols (.cols .cell .cell) .cell)))], [(2038179, 1015537462, 0), (2038219, 1012220445, 0), (2038236, 1010590151, 0), (2038272,
  1007135190, 0), (2038363, 956989406, 0), (2038364, 942797734, 0), (2038365, 3091602147, 0), (2038367, 3110965255, 0), (2038428, 3149581878, 0),
  (2038514, 3160153470, 0)]),
  ([(1, .cols (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols (.cols (.cols (.cols .cell
  (.cols .cell .cell)) .cell) .cell) (.cols (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) (.cols .gone .cell))))
  (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell .cell) .cell))))) (.cols (.cols (.cols .cell
  .cell) (.cols .cell .cell)) (.cols .cell (.cols .cell .cell)))))) (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) (.cols
  (.cols (.cols .cell .cell) .cell) .cell)) (.cols .cell .cell)))], [(2300383, 1024619364, 0), (2300760, 989328924, 0), (2300773, 977019111, 0),
  (2300780, 951239889, 0), (2300781, 3064692315, 0), (2300782, 3100128765, 0), (2300785, 3116379683, 0), (2301946, 3185261587, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))) (.cols (.cols (.cols (.cols .cell (.cols .cell (.cols (.cols .cell .cell)
  (.cols (.cols .cell (.cols (.cols .cell .gone) .gone)) (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)))))) (.cols (.cols (.cols (.cols
  (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell)) (.cols .cell .cell))) (.cols (.cols
  (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) .cell))) (.cols (.cols (.cols .cell .cell) .cell) .cell)))], [(2562827, 1023819380, 0),
  (2562902, 1020596534, 0), (2563018, 1014905835, 0), (2563171, 987041858, 0), (2563183, 973854253, 0), (2563186, 965246804, 0), (2563188, 950282472,
  0), (2563189, 3075873560, 0), (2563190, 3101274388, 0), (2563221, 3141523833, 0)])]

theorem run5_11Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 10 33 10 8 4 2048 0 5 0 32 202751 204799 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10)] [(11, 1)] run5_11Hard run5_11Cuts 0 10 = true := by decide +kernel

theorem run5_11Table : hardAll true 69 0 run5_11Hard = true := by decide +kernel

theorem run5_11Codes : codes true 69 0 run5_11Cuts = true := by decide +kernel

def run5_12Hard : List Nat := []

def run5_12Cuts : Marks := [([(1, .cols (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols (.cols .cell .cell) .cell) .cell)))
  (.cols (.cols (.cols (.cols (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)) .cell) (.cols .cell .cell)) (.cols (.cols .cell (.cols
  .cell (.cols (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))) (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell
  .gone) .gone)) (.cols (.cols (.cols .cell .cell) .cell) .cell))))) (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols .cell
  .cell)) (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell) .cell)))) (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell .cell))
  (.cols .cell (.cols .cell (.cols .cell .cell)))) (.cols .cell .cell))))], [(2825416, 1015114629, 0), (2825575, 983858841, 0), (2825580, 978375017,
  0), (2825582, 975224488, 0), (2825584, 971069028, 0), (2825588, 948179247, 0), (2825589, 3086029268, 0), (2825590, 3103562627, 0), (2825593,
  3117378123, 0), (2825630, 3145233922, 0), (2825804, 3164751150, 0), (2825846, 3166833293, 0), (2826133, 3176011595, 0)]),
  ([(1, .cols (.cols .cell .cell) (.cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))) (.cols (.cols (.cols .cell (.cols
  (.cols .cell .cell) (.cols (.cols .cell (.cols .cell (.cols (.cols .cell .gone) .gone))) (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols
  (.cols .cell .cell) .cell)) (.cols .cell .cell))))) (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols .cell .cell)) (.cols .cell
  (.cols .cell .cell)))) (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)))))], [(3087201, 1032971326, 0), (3087976, 971703306, 0),
  (3087978, 965356124, 0), (3087980, 950353152, 0), (3087981, 3076774659, 0), (3087982, 3101570352, 0), (3087984, 3113773896, 0), (3087995,
  3131789943, 0), (3087998, 3134171480, 0), (3088047, 3150473655, 0), (3088067, 3154283228, 0), (3088260, 3168016524, 0)]),
  ([(1, .cols .cell (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell .cell) (.cols (.cols (.cols .cell (.cols .cell .cell))
  (.cols (.cols (.cols .cell .cell) (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .gone)))) (.cols (.cols (.cols (.cols (.cols .gone .cell)
  (.cols .cell .cell)) (.cols .cell .cell)) (.cols (.cols .cell (.cols .cell .cell)) .cell)) (.cols (.cols .cell .cell) .cell)))) (.cols (.cols (.cols
  (.cols .cell .cell) .cell) (.cols .cell .cell)) (.cols .cell .cell))))))], [(3349235, 1037300409, 0), (3350085, 1020597440, 0), (3350329, 996144610,
  0), (3350360, 973888031, 0), (3350365, 949189325, 0), (3350366, 3082709801, 0), (3350367, 3102912982, 0), (3350378, 3130347766, 0)]),
  ([(1, .cols (.cols .cell .cell) (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols
  (.cols .cell (.cols .cell .cell)) .cell))))))))], [(3611712, 1036188448, 0), (3612133, 1030241977, 0), (3612610, 1011670814, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell))))))], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell))))], [(4135328, 1045088251, 0)])]

theorem run5_12Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 10 33 10 8 4 2048 0 5 0 32 202751 204799 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10)] [(11, 1)] run5_12Hard run5_12Cuts 10 16 = true := by decide +kernel

theorem run5_12Table : hardAll true 69 0 run5_12Hard = true := by decide +kernel

theorem run5_12Codes : codes true 69 0 run5_12Cuts = true := by decide +kernel

def run5_13Hard : List Nat := []

def run5_13Cuts : Marks := [([(1, .cols (.cols .cell .cell) (.cols .cell .cell))], []),
  ([(1, .cols .cell .cell)], []),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell)], [(729883, 3199073459, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)) .cell) .cell) .cell)], [(992743, 3200458947, 0)]),
  ([(1, .cols .cell .cell)], [(1255326, 3200996369, 0)]),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([(1, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell)], []),
  ([(1, .cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell)))], []),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([(1, .cols (.cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))) (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols .cell
  .cell))], []),
  ([(1, .cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols .cell .cell))) (.cols .cell .cell))], [(2826607, 3183615732, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell))], []),
  ([(1, .cols (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell)) (.cols (.cols .cell (.cols .cell
  .cell)) (.cols .cell .cell)))], [(3350528, 3161971958, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell))) (.cols (.cols (.cols (.cols .cell (.cols .cell
  (.cols .cell .cell))) (.cols (.cols .gone (.cols .gone .cell)) (.cols (.cols .cell .cell) .cell))) (.cols (.cols (.cols .cell .cell) (.cols (.cols
  .cell .cell) .cell)) (.cols .cell (.cols .cell .cell)))) (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols (.cols .cell (.cols .cell .cell))
  .cell) .cell)))) (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell)))) (.cols .cell .cell)) (.cols .cell
  .cell))], [(3612743, 949359500, 0), (3612744, 3082380726, 0), (3612745, 3102918624, 0), (3612749, 3120599564, 0), (3612751, 3123818416, 0),
  (3612902, 3161678879, 0), (3612919, 3162951091, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols (.cols .cell (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols
  .cell (.cols .cell .gone)) (.cols .gone (.cols .cell .cell)))) (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell
  .cell)))) (.cols (.cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols .cell .cell)))) (.cols (.cols .cell
  .cell) .cell))) (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) .cell) .cell)) (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell)
  .cell))], [(3874991, 1010798184, 0), (3875038, 1005474378, 0), (3875109, 974763986, 0), (3875113, 962293066, 0), (3875114, 955325915, 0), (3875115,
  934117014, 0), (3875116, 3097124878, 0), (3875175, 3149455231, 0), (3875706, 3177590304, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols .cell (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell))) (.cols
  (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell))))) (.cols (.cols (.cols (.cols (.cols
  (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols (.cols (.cols .cell .gone) (.cols .gone .cell)) (.cols .cell .cell))) (.cols (.cols
  .cell (.cols .cell .cell)) .cell)) (.cols (.cols .cell .cell) (.cols (.cols (.cols .cell .cell) .cell) .cell))) (.cols .cell .cell)) (.cols (.cols
  .cell .cell) (.cols (.cols .cell .cell) .cell))) (.cols (.cols .cell .cell) .cell))) (.cols (.cols .cell .cell) (.cols .cell (.cols .cell (.cols
  .cell .cell)))))], [(4137072, 1025365336, 0), (4137160, 1022884282, 0), (4137444, 996313906, 0), (4137446, 995499466, 0), (4137470, 981589110, 0),
  (4137478, 963828449, 0), (4137479, 957306467, 0), (4137480, 942621841, 0), (4137481, 3093222256, 0), (4137483, 3112092448, 0), (4137484, 3115394482,
  0), (4137500, 3136513735, 0), (4137501, 3137329515, 0)])]

theorem run5_13Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 10 33 10 8 4 2048 0 5 0 32 204799 206847 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10)] [(11, 1)] run5_13Hard run5_13Cuts 0 16 = true := by decide +kernel

theorem run5_13Table : hardAll true 69 0 run5_13Hard = true := by decide +kernel

theorem run5_13Codes : codes true 69 0 run5_13Cuts = true := by decide +kernel

def run5_14Hard : List Nat := []

def run5_14Cuts : Marks := [([], []),
  ([(4, .cols .cell .cell), (11, .cols .cell (.cols .cell .cell))], [(479150, 3218656693, 6)]),
  ([(11, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([(10, .cols .cell .cell), (11, .cols .cell .cell)], []),
  ([(8, .cols (.cols .cell .cell) .cell)], []),
  ([(4, .cols .cell .cell), (8, .cols .cell .cell), (10, .cols .cell .cell)], [(1518493, 3203563475, 10)]),
  ([(4, .cols .cell .cell), (11, .cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell))], []),
  ([(5, .cols (.cols .cell .cell) .cell), (10, .cols (.cols (.cols .cell .cell) .cell) .cell), (11, .cols (.cols .cell .cell) .cell)], [(2042492,
  3200867990, 10)]),
  ([(11, .cols (.cols .cell .cell) .cell)], []),
  ([(9, .cols .cell .cell)], [(2578611, 3219781423, 4), (2588115, 3228343271, 0)]),
  ([(7, .cols .cell .cell), (9, .cols .cell .cell), (10, .cols .cell (.cols .cell .cell)), (11, .cols .cell .cell)], [(2836993, 3215022684, 6)]),
  ([(7, .cols .cell .cell), (10, .cols .cell .cell), (11, .cols .cell .cell)], [(3112122, 3227858780, 0)]),
  ([(11, .cols (.cols .cell .cell) (.cols .cell .cell))], [(3355313, 3204332727, 9)]),
  ([(11, .cols (.cols .cell .cell) .cell)], [(3621196, 3211276693, 7)]),
  ([(8, .cols .cell .cell), (9, .cols (.cols .cell .cell) .cell), (11, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(3882408, 3209021256, 8)]),
  ([(3, .cols .cell .cell), (8, .cols .cell (.cols (.cols .cell (.cols .cell (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell)
  .cell))) .cell)), (9, .cols (.cols .cell .cell) .cell), (11, .cols (.cols .cell .cell) .cell)], [(4146967, 3213279373, 7), (4148727, 3215269463, 6),
  (4152073, 3219462683, 4)])]

theorem run5_14Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 11 33 10 8 4 2048 0 5 0 32 206847 229375 [(0, 2), (0, 3), (0, 4), (0,
  5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11)] [(11, 11)] run5_14Hard run5_14Cuts 0 16 = true := by decide +kernel

theorem run5_14Table : hardAll true 69 0 run5_14Hard = true := by decide +kernel

theorem run5_14Codes : codes true 69 0 run5_14Cuts = true := by decide +kernel

def run5_15Hard : List Nat := [1031103, 1555698]

def run5_15Cuts : Marks := [([], []),
  ([], []),
  ([], [(773803, 3246931503, 5)]),
  ([], []),
  ([(11, .cols .cell .cell), (12, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([], []),
  ([], []),
  ([(6, .cols .cell (.cols .cell .cell))], []),
  ([(11, .cols .cell .cell)], []),
  ([], []),
  ([(16, .cols .cell .cell)], []),
  ([], [(3126932, 3240011981, 10)]),
  ([], []),
  ([(11, .cols .cell .cell)], []),
  ([(11, .cols .cell .cell)], [(3913734, 3240242013, 9)]),
  ([(5, .cols .cell .cell)], [])]

theorem run5_15Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 11 33 10 8 4 2048 0 5 0 32 229375 254463 [(0, 8), (0, 9), (0, 10), (0,
  11)] [(11, 8), (10, 8), (9, 1)] run5_15Hard run5_15Cuts 0 16 = true := by decide +kernel

theorem run5_15Table : hardAll true 69 0 run5_15Hard = true := by decide +kernel

theorem run5_15Codes : codes true 69 0 run5_15Cuts = true := by decide +kernel

def run5_16Hard : List Nat := []

def run5_16Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [(1042806, 3257339232, 22)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(2880647, 3265979524, 14)]),
  ([], []),
  ([], []),
  ([], []),
  ([(15, .cols .cell .cell)], []),
  ([], [])]

theorem run5_16Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 9 33 10 8 4 2048 0 5 0 32 254463 261311 [(0, 6), (0, 7), (0, 8), (0,
  9)] [(9, 7), (8, 8), (7, 8), (6, 3)] run5_16Hard run5_16Cuts 0 16 = true := by decide +kernel

theorem run5_16Table : hardAll true 69 0 run5_16Hard = true := by decide +kernel

theorem run5_16Codes : codes true 69 0 run5_16Cuts = true := by decide +kernel

def run5_17Hard : List Nat := []

def run5_17Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(2882877, 3283583041, 26)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run5_17Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 6 33 10 8 4 2048 0 5 0 32 261311 262071 [(0, 3), (0, 4), (0, 5), (0,
  6)] [(6, 5), (5, 8), (4, 8), (3, 7)] run5_17Hard run5_17Cuts 0 16 = true := by decide +kernel

theorem run5_17Table : hardAll true 69 0 run5_17Hard = true := by decide +kernel

theorem run5_17Codes : codes true 69 0 run5_17Cuts = true := by decide +kernel

def run5_18Hard : List Nat := []

def run5_18Cuts : Marks := [([], []),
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

theorem run5_18Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 3 33 10 8 4 2048 0 5 0 32 262071 262139 [(0, 0), (0, 1), (0, 2), (0,
  3)] [(3, 1), (2, 8), (1, 9), (0, 10)] run5_18Hard run5_18Cuts 0 16 = true := by decide +kernel

theorem run5_18Table : hardAll true 69 0 run5_18Hard = true := by decide +kernel

theorem run5_18Codes : codes true 69 0 run5_18Cuts = true := by decide +kernel

def run5_19Hard : List Nat := []

def run5_19Cuts : Marks := [([], []),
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

theorem run5_19Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 0 33 10 8 4 2048 0 5 0 32 262139 262144 [(0, 0)] [(0, 5)] run5_19Hard
  run5_19Cuts 0 16 = true := by decide +kernel

theorem run5_19Table : hardAll true 69 0 run5_19Hard = true := by decide +kernel

theorem run5_19Codes : codes true 69 0 run5_19Cuts = true := by decide +kernel

def run5_20Hard : List Nat := []

def run5_20Cuts : Marks := [([], []),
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

theorem run5_20Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 2 33 10 8 4 2048 0 5 0 32 1 55 [(0, 0), (0, 1), (0, 2)] [(0, 14), (1,
  8), (2, 6)] run5_20Hard run5_20Cuts 16 32 = true := by decide +kernel

theorem run5_20Table : hardAll true 69 0 run5_20Hard = true := by decide +kernel

theorem run5_20Codes : codes true 69 0 run5_20Cuts = true := by decide +kernel

def run5_21Hard : List Nat := []

def run5_21Cuts : Marks := [([], []),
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

theorem run5_21Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 6 33 10 8 4 2048 0 5 0 32 55 639 [(0, 2), (0, 3), (0, 4), (0, 5), (0,
  6)] [(2, 2), (3, 8), (4, 8), (5, 8), (6, 2)] run5_21Hard run5_21Cuts 16 32 = true := by decide +kernel

theorem run5_21Table : hardAll true 69 0 run5_21Hard = true := by decide +kernel

theorem run5_21Codes : codes true 69 0 run5_21Cuts = true := by decide +kernel

def run5_22Hard : List Nat := [7082353]

def run5_22Cuts : Marks := [([], []),
  ([], []),
  ([], [(4723277, 1114588429, 2)]),
  ([], []),
  ([], []),
  ([], []),
  ([(7, .cols .cell .cell)], []),
  ([], []),
  ([], [(6297117, 1112085780, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(3, .cols (.cols .cell .cell) .cell)], [])]

theorem run5_22Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 9 33 10 8 4 2048 0 5 0 32 639 6143 [(0, 6), (0, 7), (0, 8), (0, 9)]
  [(6, 6), (7, 8), (8, 8), (9, 4)] run5_22Hard run5_22Cuts 16 32 = true := by decide +kernel

theorem run5_22Table : hardAll true 69 0 run5_22Hard = true := by decide +kernel

theorem run5_22Codes : codes true 69 0 run5_22Cuts = true := by decide +kernel

end AsIf.Digamma
