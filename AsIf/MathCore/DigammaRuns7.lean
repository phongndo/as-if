import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run1, run2. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run1_44Hard : List Nat := []

def run1_44Cuts : Marks := [([], [(3368130, 3226313112, 4)]),
  ([], [])]

theorem run1_44Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 3301375 3407871 [(0, 13)] [(13, 13)]
  run1_44Hard run1_44Cuts 0 2 = true := by decide +kernel

theorem run1_44Table : hardAll true 65 0 run1_44Hard = true := by decide +kernel

theorem run1_44Codes : codes true 65 0 run1_44Cuts = true := by decide +kernel

def run1_45Hard : List Nat := []

def run1_45Cuts : Marks := [([], []),
  ([], [(7626436, 3227209882, 10), (7677869, 3229048386, 3), (7689108, 3229482630, 2)])]

theorem run1_45Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 3407871 3514367 [(0, 13)] [(13, 13)]
  run1_45Hard run1_45Cuts 0 2 = true := by decide +kernel

theorem run1_45Table : hardAll true 65 0 run1_45Hard = true := by decide +kernel

theorem run1_45Codes : codes true 65 0 run1_45Cuts = true := by decide +kernel

def run1_46Hard : List Nat := []

def run1_46Cuts : Marks := [([], []),
  ([], [(7798830, 3232064451, 1), (7806352, 3232269129, 1)])]

theorem run1_46Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 3514367 3620863 [(0, 13)] [(13, 13)]
  run1_46Hard run1_46Cuts 0 2 = true := by decide +kernel

theorem run1_46Table : hardAll true 65 0 run1_46Hard = true := by decide +kernel

theorem run1_46Codes : codes true 65 0 run1_46Cuts = true := by decide +kernel

def run1_47Hard : List Nat := []

def run1_47Cuts : Marks := [([], [(3704069, 3235790803, 2), (3726304, 3236677544, 0)]),
  ([], [])]

theorem run1_47Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 3620863 3727359 [(0, 13)] [(13, 13)]
  run1_47Hard run1_47Cuts 0 2 = true := by decide +kernel

theorem run1_47Table : hardAll true 65 0 run1_47Hard = true := by decide +kernel

theorem run1_47Codes : codes true 65 0 run1_47Cuts = true := by decide +kernel

def run1_48Hard : List Nat := []

def run1_48Cuts : Marks := [([(9, .cols (.cols .cell .cell) .cell)], []),
  ([], [(7990889, 3238786154, 4), (8009307, 3239337482, 2)])]

theorem run1_48Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 3727359 3833855 [(0, 11), (0, 12), (0, 13)]
  [(13, 13)] run1_48Hard run1_48Cuts 0 2 = true := by decide +kernel

theorem run1_48Table : hardAll true 65 0 run1_48Hard = true := by decide +kernel

theorem run1_48Codes : codes true 65 0 run1_48Cuts = true := by decide +kernel

def run1_49Hard : List Nat := []

def run1_49Cuts : Marks := [([], []),
  ([], [])]

theorem run1_49Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 3833855 3940351 [(0, 13)] [(13, 13)]
  run1_49Hard run1_49Cuts 0 2 = true := by decide +kernel

theorem run1_49Table : hardAll true 65 0 run1_49Hard = true := by decide +kernel

theorem run1_49Codes : codes true 65 0 run1_49Cuts = true := by decide +kernel

def run1_50Hard : List Nat := []

def run1_50Cuts : Marks := [([], [(3946994, 3245894306, 12), (4002139, 3248715261, 5), (4020758, 3249949991, 3)]),
  ([], [(8195938, 3248552482, 5), (8217031, 3249963720, 2)])]

theorem run1_50Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 3940351 4046847 [(0, 13)] [(13, 13)]
  run1_50Hard run1_50Cuts 0 2 = true := by decide +kernel

theorem run1_50Table : hardAll true 65 0 run1_50Hard = true := by decide +kernel

theorem run1_50Codes : codes true 65 0 run1_50Cuts = true := by decide +kernel

def run1_51Hard : List Nat := []

def run1_51Cuts : Marks := [([], [(4093467, 3256946917, 8)]),
  ([(11, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(8243127, 3252272751, 13)])]

theorem run1_51Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 4046847 4136959 [(0, 10), (0, 11), (0, 12),
  (0, 13)] [(13, 8), (12, 6)] run1_51Hard run1_51Cuts 0 2 = true := by decide +kernel

theorem run1_51Table : hardAll true 65 0 run1_51Hard = true := by decide +kernel

theorem run1_51Codes : codes true 65 0 run1_51Cuts = true := by decide +kernel

def run1_52Hard : List Nat := []

def run1_52Cuts : Marks := [([], []),
  ([], [(8335513, 3264931595, 21)])]

theorem run1_52Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 12 33 11 19 6 8192 9 3 0 2 4136959 4183039 [(0, 10), (0, 11), (0, 12)]
  [(12, 4), (11, 10), (10, 9)] run1_52Hard run1_52Cuts 0 2 = true := by decide +kernel

theorem run1_52Table : hardAll true 65 0 run1_52Hard = true := by decide +kernel

theorem run1_52Codes : codes true 65 0 run1_52Cuts = true := by decide +kernel

def run1_53Hard : List Nat := []

def run1_53Cuts : Marks := [([], []),
  ([], [(8384906, 3297603374, 11)])]

theorem run1_53Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 10 33 11 19 6 8192 9 3 0 2 4183039 4192639 [(0, 7), (0, 8), (0, 9), (0,
  10)] [(10, 1), (9, 10), (8, 10), (7, 7)] run1_53Hard run1_53Cuts 0 2 = true := by decide +kernel

theorem run1_53Table : hardAll true 65 0 run1_53Hard = true := by decide +kernel

theorem run1_53Codes : codes true 65 0 run1_53Cuts = true := by decide +kernel

def run1_54Hard : List Nat := []

def run1_54Cuts : Marks := [([], []),
  ([], [])]

theorem run1_54Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 7 33 11 19 6 8192 9 3 0 2 4192639 4194079 [(0, 4), (0, 5), (0, 6), (0,
  7)] [(7, 3), (6, 10), (5, 10), (4, 6)] run1_54Hard run1_54Cuts 0 2 = true := by decide +kernel

theorem run1_54Table : hardAll true 65 0 run1_54Hard = true := by decide +kernel

theorem run1_54Codes : codes true 65 0 run1_54Cuts = true := by decide +kernel

def run1_55Hard : List Nat := []

def run1_55Cuts : Marks := [([], []),
  ([], [])]

theorem run1_55Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 4 33 11 19 6 8192 9 3 0 2 4194079 4194273 [(0, 1), (0, 2), (0, 3), (0,
  4)] [(4, 4), (3, 10), (2, 10), (1, 5)] run1_55Hard run1_55Cuts 0 2 = true := by decide +kernel

theorem run1_55Table : hardAll true 65 0 run1_55Hard = true := by decide +kernel

theorem run1_55Codes : codes true 65 0 run1_55Cuts = true := by decide +kernel

def run1_56Hard : List Nat := []

def run1_56Cuts : Marks := [([], []),
  ([], [])]

theorem run1_56Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 1 33 11 19 6 8192 9 3 0 2 4194273 4194304 [(0, 0), (0, 1)] [(1, 6), (0,
  19)] run1_56Hard run1_56Cuts 0 2 = true := by decide +kernel

theorem run1_56Table : hardAll true 65 0 run1_56Hard = true := by decide +kernel

theorem run1_56Codes : codes true 65 0 run1_56Cuts = true := by decide +kernel

def run2_0Hard : List Nat := []

def run2_0Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run2_0Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 3 33 10 14 5 4096 9 3 0 4 1 95 [(0, 0), (0, 1), (0, 2), (0, 3)] [(0,
  14), (1, 8), (2, 8), (3, 4)] run2_0Hard run2_0Cuts 0 4 = true := by decide +kernel

theorem run2_0Table : hardAll true 66 0 run2_0Hard = true := by decide +kernel

theorem run2_0Codes : codes true 66 0 run2_0Cuts = true := by decide +kernel

def run2_1Hard : List Nat := []

def run2_1Cuts : Marks := [([], [(972, 1158082840, 6)]),
  ([], []),
  ([], []),
  ([], [])]

theorem run2_1Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 7 33 10 14 5 4096 9 3 0 4 95 1791 [(0, 3), (0, 4), (0, 5), (0, 6), (0,
  7)] [(3, 4), (4, 8), (5, 8), (6, 8), (7, 6)] run2_1Hard run2_1Cuts 0 4 = true := by decide +kernel

theorem run2_1Table : hardAll true 66 0 run2_1Hard = true := by decide +kernel

theorem run2_1Codes : codes true 66 0 run2_1Cuts = true := by decide +kernel

def run2_2Hard : List Nat := []

def run2_2Cuts : Marks := [([], []),
  ([], [(2114325, 1123522943, 2)]),
  ([(20, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell)], [])]

theorem run2_2Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 11 33 10 14 5 4096 9 3 0 4 1791 22527 [(0, 7), (0, 8), (0, 9), (0, 10),
  (0, 11)] [(7, 2), (8, 8), (9, 8), (10, 8), (11, 3)] run2_2Hard run2_2Cuts 0 4 = true := by decide +kernel

theorem run2_2Table : hardAll true 66 0 run2_2Hard = true := by decide +kernel

theorem run2_2Codes : codes true 66 0 run2_2Cuts = true := by decide +kernel

def run2_3Hard : List Nat := [36711]

def run2_3Cuts : Marks := [([], [(40706, 1112792371, 11)]),
  ([(5, .cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))), (11, .cols .cell (.cols .cell .cell))], []),
  ([(12, .cols .cell .cell), (13, .cols (.cols .cell (.cols .cell .cell)) .cell)], [(4271247, 1105730475, 2)]),
  ([(12, .cols .cell .cell)], [])]

theorem run2_3Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 12 33 10 14 5 4096 9 3 0 4 22527 86015 [(0, 8), (0, 9), (0, 10), (0,
  11), (0, 12)] [(11, 5), (12, 13)] run2_3Hard run2_3Cuts 0 4 = true := by decide +kernel

theorem run2_3Table : hardAll true 66 0 run2_3Hard = true := by decide +kernel

theorem run2_3Codes : codes true 66 0 run2_3Cuts = true := by decide +kernel

def run2_4Hard : List Nat := []

def run2_4Cuts : Marks := [([], []),
  ([], []),
  ([(15, .cols .cell (.cols (.cols .cell .cell) .cell))], [(4320910, 1100085891, 9)]),
  ([], [(6423930, 1099770795, 7)])]

theorem run2_4Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 12 33 10 14 5 4096 9 3 0 4 86015 163839 [(0, 9), (0, 10), (0, 11), (0,
  12)] [(12, 19)] run2_4Hard run2_4Cuts 0 4 = true := by decide +kernel

theorem run2_4Table : hardAll true 66 0 run2_4Hard = true := by decide +kernel

theorem run2_4Codes : codes true 66 0 run2_4Cuts = true := by decide +kernel

def run2_5Hard : List Nat := [4389615]

def run2_5Cuts : Marks := [([], []),
  ([], [(2309193, 1093958059, 7)]),
  ([], []),
  ([], [(6474154, 1095990423, 14), (6514857, 1093731889, 4)])]

theorem run2_5Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 12 33 10 14 5 4096 9 3 0 4 163839 241663 [(0, 12)] [(12, 19)] run2_5Hard
  run2_5Cuts 0 4 = true := by decide +kernel

theorem run2_5Table : hardAll true 66 0 run2_5Hard = true := by decide +kernel

theorem run2_5Codes : codes true 66 0 run2_5Cuts = true := by decide +kernel

def run2_6Hard : List Nat := []

def run2_6Cuts : Marks := [([], [(287945, 1090898426, 7)]),
  ([], [(2411893, 1090298529, 1)]),
  ([(1, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell)], [(4440852, 1092622906, 17), (4472060, 1091570152, 10)]),
  ([], [(6584859, 1091269267, 6)])]

theorem run2_6Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 12 33 10 14 5 4096 9 3 0 4 241663 319487 [(0, 8), (0, 9), (0, 10), (0,
  11), (0, 12)] [(12, 19)] run2_6Hard run2_6Cuts 0 4 = true := by decide +kernel

theorem run2_6Table : hardAll true 66 0 run2_6Hard = true := by decide +kernel

theorem run2_6Codes : codes true 66 0 run2_6Cuts = true := by decide +kernel

def run2_7Hard : List Nat := []

def run2_7Cuts : Marks := [([], [(359391, 1088010110, 9)]),
  ([], []),
  ([], [(4521430, 1090069644, 17), (4561539, 1088467835, 7), (4564616, 1088358012, 6)]),
  ([], [])]

theorem run2_7Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 12 33 10 14 5 4096 9 3 0 4 319487 397311 [(0, 12)] [(12, 19)] run2_7Hard
  run2_7Cuts 0 4 = true := by decide +kernel

theorem run2_7Table : hardAll true 66 0 run2_7Hard = true := by decide +kernel

theorem run2_7Codes : codes true 66 0 run2_7Cuts = true := by decide +kernel

def run2_8Hard : List Nat := []

def run2_8Cuts : Marks := [([], []),
  ([], [(2497287, 1087033507, 18)]),
  ([], [(4597500, 1087278428, 17)]),
  ([], [])]

theorem run2_8Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 12 33 10 14 5 4096 9 3 0 4 397311 475135 [(0, 12)] [(12, 19)] run2_8Hard
  run2_8Cuts 0 4 = true := by decide +kernel

theorem run2_8Table : hardAll true 66 0 run2_8Hard = true := by decide +kernel

theorem run2_8Codes : codes true 66 0 run2_8Cuts = true := by decide +kernel

def run2_9Hard : List Nat := []

def run2_9Cuts : Marks := [([], [(517319, 1083739287, 8)]),
  ([], [(2577306, 1084927821, 17), (2621791, 1083994324, 6)]),
  ([], [(4701822, 1084673882, 11)]),
  ([], [(6772004, 1085545702, 17)])]

theorem run2_9Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 12 33 10 14 5 4096 9 3 0 4 475135 552959 [(0, 12)] [(12, 19)] run2_9Hard
  run2_9Cuts 0 4 = true := by decide +kernel

theorem run2_9Table : hardAll true 66 0 run2_9Hard = true := by decide +kernel

theorem run2_9Codes : codes true 66 0 run2_9Cuts = true := by decide +kernel

end AsIf.Digamma
