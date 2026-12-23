import AsIf.MathCore.DigammaCodes
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run1. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run1_34Hard : List Nat := []

def run1_34Cuts : Marks := [([], []),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols (.cols .cell .cell) (.cols
  (.cols .cell .cell) .cell))))], [(6851131, 1018214012, 0), (6851241, 1018050837, 0), (6854753, 1010647719, 0), (6855195, 1009332976, 0), (6855308,
  1008996790, 0), (6856144, 1006384632, 0), (6856454, 1004538740, 0)])]

theorem run1_34Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 2654207 2662399 [(0, 8), (0, 9), (0, 10),
  (0, 11), (0, 13)] [(13, 1)] run1_34Hard run1_34Cuts 0 2 = true := by decide +kernel

theorem run1_34Table : hardAll true 65 0 run1_34Hard = true := by decide +kernel

theorem run1_34Codes : codes true 65 0 run1_34Cuts = true := by decide +kernel

def run1_35Hard : List Nat := []

def run1_35Cuts : Marks := [([(1, .cols .cell .cell)], [])]

theorem run1_35Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 12 33 11 19 6 8192 9 3 0 2 2662399 2670591 [(0, 12)] [(13, 1)]
  run1_35Hard run1_35Cuts 0 1 = true := by decide +kernel

theorem run1_35Table : hardAll true 65 0 run1_35Hard = true := by decide +kernel

theorem run1_35Codes : codes true 65 0 run1_35Cuts = true := by decide +kernel

def run1_36Hard : List Nat := []

def run1_36Cuts : Marks := [([(1, .cols (.cols (.cols (.cols .cell (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)))) (.cols (.cols (.cols (.cols .cell
  .cell) .cell) (.cols .cell .cell)) (.cols (.cols (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)) .cell) (.cols (.cols .cell (.cols
  (.cols .cell (.cols .cell .cell)) (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols .cell (.cols .cell (.cols (.cols .cell .cell)
  .cell)))))))) (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols (.cols (.cols .cell (.cols .cell (.cols
  .cell .cell))) .cell) (.cols (.cols .cell .cell) (.cols .cell (.cols .cell (.cols .cell .cell)))))) (.cols (.cols (.cols (.cols .cell .cell) (.cols
  (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols .cell .gone))) (.cols .gone (.cols (.cols (.cols .gone (.cols .cell .cell)) (.cols .cell
  .cell)) (.cols .cell (.cols (.cols .cell .cell) .cell))))) (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell))) (.cols (.cols
  .cell (.cols .cell .cell)) (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols .cell .cell))))) (.cols (.cols (.cols (.cols (.cols (.cols .cell
  .cell) .cell) .cell) (.cols .cell .cell)) (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell))) (.cols (.cols
  .cell .cell) .cell))) (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols
  .cell .cell) .cell)))) (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)) (.cols .cell
  .cell))))) (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))))) (.cols (.cols
  (.cols (.cols .cell .cell) .cell) .cell) .cell)) (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols (.cols .cell (.cols (.cols (.cols
  .cell .cell) .cell) .cell)) (.cols (.cols .cell .cell) .cell))))))], [(6856754, 1002752018, 0), (6857307, 999457522, 0), (6857585, 997357371, 0),
  (6857726, 995676632, 0), (6857747, 995426295, 0), (6857785, 994973294, 0), (6857808, 994699104, 0), (6857966, 992815420, 0), (6858127, 990895758,
  0), (6858257, 988835386, 0), (6858278, 988334527, 0), (6858304, 987714407, 0), (6858306, 987666705, 0), (6858316, 987428195, 0), (6858327,
  987165831, 0), (6858338, 986903465, 0), (6858349, 986641097, 0), (6858399, 985448490, 0), (6858581, 980746967, 0), (6858586, 980508410, 0),
  (6858601, 979792737, 0), (6858732, 973542211, 0), (6858745, 972765269, 0), (6858786, 968852456, 0), (6858824, 965225849, 0), (6858853, 960226299,
  0), (6858856, 959653657, 0), (6858858, 959271896, 0), (6858865, 957935724, 0), (6858874, 956134249, 0), (6858878, 954607181, 0), (6858883,
  952698341, 0), (6858884, 952316572, 0), (6858897, 946794397, 0), (6858905, 940686020, 0), (6858907, 938793744, 0), (6858908, 937266642, 0),
  (6858909, 935739540, 0), (6858910, 934212437, 0), (6858911, 932685332, 0), (6858912, 931158227, 0), (6858913, 928126752, 0), (6858914, 925072537,
  0), (6858915, 921289758, 0), (6858916, 915181319, 0), (6858917, 901605294, 0), (6858918, 3048697040, 0), (6858919, 3062567000, 0), (6858920,
  3068675456, 0), (6858921, 3072507222, 0), (6858922, 3075561455, 0), (6858923, 3078615689, 0), (6858924, 3080144531, 0), (6858925, 3081671650, 0),
  (6858926, 3083198770, 0), (6858927, 3084725892, 0), (6858928, 3086253014, 0), (6858932, 3089684629, 0), (6858933, 3090448193, 0), (6858955,
  3101321543, 0), (6858956, 3101703331, 0), (6858958, 3102466907, 0), (6858984, 3108089232, 0), (6858987, 3108661925, 0), (6858996, 3110380015, 0),
  (6859024, 3113949409, 0), (6859035, 3114999379, 0), (6859045, 3115953905, 0), (6859047, 3116144811, 0), (6859070, 3118340249, 0), (6859093,
  3120535722, 0), (6859161, 3123794533, 0), (6859255, 3128281328, 0), (6859489, 3134201319, 0), (6859509, 3134678734, 0), (6859889, 3140545135, 0),
  (6859993, 3141786795, 0), (6860128, 3143398700, 0), (6860319, 3145679504, 0), (6860632, 3147572906, 0), (6860663, 3147758051, 0), (6860747,
  3148259757, 0), (6860846, 3148851092, 0), (6860902, 3149185601, 0), (6861315, 3151653015, 0), (6861537, 3152979619, 0), (6861614, 3153439795, 0),
  (6861700, 3153953786, 0), (6862028, 3155015509, 0), (6862818, 3157377549, 0), (6862875, 3157548025, 0), (6862883, 3157571951, 0), (6863323,
  3158888143, 0), (6863516, 3159465600, 0), (6863862, 3160501029, 0), (6863905, 3160629727, 0)])]

theorem run1_36Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 9 33 11 19 6 8192 9 3 0 2 2662399 2670591 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9)] [(13, 1)] run1_36Hard run1_36Cuts 1 2 = true := by decide +kernel

theorem run1_36Table : hardAll true 65 0 run1_36Hard = true := by decide +kernel

theorem run1_36Codes1 : codes true 65 0 (someMarks 0 32 run1_36Cuts) = true := by decide +kernel

theorem run1_36Codes2 : codes true 65 0 (someMarks 32 64 run1_36Cuts) = true := by decide +kernel

theorem run1_36Codes3 : codes true 65 0 (someMarks 64 96 run1_36Cuts) = true := by decide +kernel

theorem run1_36Codes : codes true 65 0 run1_36Cuts = true := codes_whole (codes_join (codes_join run1_36Codes1 run1_36Codes2) run1_36Codes3) (by decide +kernel)

def run1_37Hard : List Nat := []

def run1_37Cuts : Marks := [([], [(2682108, 3198531309, 4), (2688651, 3199146244, 3)]),
  ([(1, .cols .cell .cell), (2, .cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))), (3, .cols .cell .cell), (4, .cols (.cols (.cols .cell
  (.cols .cell .cell)) (.cols .cell .cell)) .cell), (5, .cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell))), (6, .cols (.cols (.cols (.cols
  (.cols .cell .cell) .cell) .cell) .cell) (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell)))], [(6866213,
  3165024215, 5), (6869891, 3170544456, 5), (6871976, 3172287001, 5), (6872877, 3172965248, 5), (6890687, 3182872626, 2)])]

theorem run1_37Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 2670591 2719743 [(0, 8), (0, 9), (0, 10),
  (0, 11), (0, 12), (0, 13)] [(13, 6)] run1_37Hard run1_37Cuts 0 2 = true := by decide +kernel

theorem run1_37Table : hardAll true 65 0 run1_37Hard = true := by decide +kernel

theorem run1_37Codes : codes true 65 0 run1_37Cuts = true := by decide +kernel

def run1_38Hard : List Nat := []

def run1_38Cuts : Marks := [([(7, .cell), (9, .cols .cell .cell)], [(2753282, 3204917877, 6), (2778783, 3206194557, 3)]),
  ([(7, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell), (9, .cols .cell .cell)], [(6924535, 3191809571, 9), (6925509, 3192000231, 9),
  (6931642, 3193204134, 8), (6935243, 3193913744, 8), (6936541, 3194170028, 8), (6956783, 3197130746, 5)])]

theorem run1_38Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 2719743 2809855 [(0, 9), (0, 10), (0, 11),
  (0, 12), (0, 13)] [(13, 11)] run1_38Hard run1_38Cuts 0 2 = true := by decide +kernel

theorem run1_38Table : hardAll true 65 0 run1_38Hard = true := by decide +kernel

theorem run1_38Codes : codes true 65 0 run1_38Cuts = true := by decide +kernel

def run1_39Hard : List Nat := []

def run1_39Cuts : Marks := [([], [(2847255, 3209768323, 6), (2867231, 3210855100, 3), (2888490, 3212035753, 1)]),
  ([(8, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(7006733, 3202255629, 10), (7014520, 3203075197, 9), (7047029, 3205504952, 5), (7068032,
  3206660571, 3)])]

theorem run1_39Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 2809855 2899967 [(0, 10), (0, 11), (0, 12),
  (0, 13)] [(13, 11)] run1_39Hard run1_39Cuts 0 2 = true := by decide +kernel

theorem run1_39Table : hardAll true 65 0 run1_39Hard = true := by decide +kernel

theorem run1_39Codes : codes true 65 0 run1_39Cuts = true := by decide +kernel

def run1_40Hard : List Nat := []

def run1_40Cuts : Marks := [([(12, .cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell)], [(2981509, 3215183806, 2)]),
  ([], [(7100145, 3208475517, 11), (7157189, 3211857378, 4), (7163917, 3212270741, 3)])]

theorem run1_40Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 2899967 2998271 [(0, 9), (0, 10), (0, 11),
  (0, 12), (0, 13)] [(13, 12)] run1_40Hard run1_40Cuts 0 2 = true := by decide +kernel

theorem run1_40Table : hardAll true 65 0 run1_40Hard = true := by decide +kernel

theorem run1_40Codes : codes true 65 0 run1_40Cuts = true := by decide +kernel

def run1_41Hard : List Nat := []

def run1_41Cuts : Marks := [([], [(3065840, 3217951785, 4)]),
  ([], [(7291319, 3216811683, 0)])]

theorem run1_41Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 2998271 3104767 [(0, 13)] [(13, 13)]
  run1_41Hard run1_41Cuts 0 2 = true := by decide +kernel

theorem run1_41Table : hardAll true 65 0 run1_41Hard = true := by decide +kernel

theorem run1_41Codes : codes true 65 0 run1_41Cuts = true := by decide +kernel

def run1_42Hard : List Nat := []

def run1_42Cuts : Marks := [([], [(3146128, 3220897554, 6), (3193326, 3222013939, 1)]),
  ([], [(7346791, 3218910070, 6)])]

theorem run1_42Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 3104767 3203071 [(0, 13)] [(13, 12)]
  run1_42Hard run1_42Cuts 0 2 = true := by decide +kernel

theorem run1_42Table : hardAll true 65 0 run1_42Hard = true := by decide +kernel

theorem run1_42Codes : codes true 65 0 run1_42Cuts = true := by decide +kernel

def run1_43Hard : List Nat := []

def run1_43Cuts : Marks := [([], [(3234425, 3222905104, 8), (3253007, 3223329138, 5), (3300073, 3224469229, 0)]),
  ([(12, .cols .cell (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell))], [(7432655, 3221881612, 7)])]

theorem run1_43Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 3203071 3301375 [(0, 8), (0, 9), (0, 10),
  (0, 11), (0, 12), (0, 13)] [(13, 12)] run1_43Hard run1_43Cuts 0 2 = true := by decide +kernel

theorem run1_43Table : hardAll true 65 0 run1_43Hard = true := by decide +kernel

theorem run1_43Codes : codes true 65 0 run1_43Cuts = true := by decide +kernel

end AsIf.Digamma
