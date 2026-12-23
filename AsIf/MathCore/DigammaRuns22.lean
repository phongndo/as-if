import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run6, run7. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run6_46Hard : List Nat := [5881660, 6797377]

def run6_46Cuts : Marks := [([], []),
  ([(9, .cols (.cols .cell .cell) .cell)], []),
  ([(7, .cols (.cols (.cols .cell .cell) .cell) .cell), (8, .cols .cell .cell)], [(4966008, 3229186113, 7), (4968892, 3234099168, 4)]),
  ([(9, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([(2, .cols .cell .cell), (3, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([(8, .cols .cell .cell)], []),
  ([(8, .cols .cell (.cols .cell (.cols .cell .cell))), (9, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([(6, .cols .cell .cell)], [(6800757, 3227975597, 7)]),
  ([(9, .cols .cell .cell)], []),
  ([(9, .cols .cell (.cols .cell .cell))], []),
  ([(6, .cols .cell .cell)], []),
  ([(6, .cols .cell .cell)], [(7718743, 3229001484, 7)]),
  ([(8, .cols .cell .cell), (9, .cols .cell .cell)], [(8108369, 3220759202, 8)]),
  ([(8, .cols .cell .cell), (9, .cols .cell .cell)], [])]

theorem run6_46Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 11 33 11 8 7 133119 0 6 1 64 112639 123903 [(1, 7), (1, 8), (1, 9), (1,
  10), (1, 11)] [(11, 2), (10, 7)] run6_46Hard run6_46Cuts 16 32 = true := by decide +kernel

theorem run6_46Table : hardAll true 70 0 run6_46Hard = true := by decide +kernel

theorem run6_46Codes : codes true 70 0 run6_46Cuts = true := by decide +kernel

def run6_47Hard : List Nat := []

def run6_47Cuts : Marks := [([(5, .cols .cell (.cols (.cols (.cols (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))) .cell) .cell) .cell))], []),
  ([], [(4714334, 3251668642, 12)]),
  ([(5, .cols .cell .cell), (16, .cols .cell .cell)], []),
  ([], [(5107227, 3250511037, 12)]),
  ([], []),
  ([], []),
  ([], [(5891721, 3245601493, 16)]),
  ([], []),
  ([], []),
  ([(10, .cols .cell .cell)], []),
  ([], []),
  ([(16, .cols (.cols (.cols .cell .cell) .cell) .cell)], []),
  ([(15, .cols .cell .cell)], []),
  ([], [(7730414, 3257234253, 8)]),
  ([], []),
  ([], [])]

theorem run6_47Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 9 33 11 8 7 133119 0 6 1 64 123903 129791 [(1, 0), (1, 1), (1, 2), (1,
  3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9)] [(9, 7), (8, 7), (7, 4)] run6_47Hard run6_47Cuts 16 32 = true := by decide +kernel

theorem run6_47Table : hardAll true 70 0 run6_47Hard = true := by decide +kernel

theorem run6_47Codes : codes true 70 0 run6_47Cuts = true := by decide +kernel

def run6_48Hard : List Nat := []

def run6_48Cuts : Marks := [([], []),
  ([], []),
  ([], [(4980536, 3290607209, 5)]),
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

theorem run6_48Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 7 33 11 8 7 133119 0 6 1 64 129791 130959 [(1, 4), (1, 5), (1, 6), (1,
  7)] [(7, 3), (6, 7), (5, 7), (4, 7)] run6_48Hard run6_48Cuts 16 32 = true := by decide +kernel

theorem run6_48Table : hardAll true 70 0 run6_48Hard = true := by decide +kernel

theorem run6_48Codes : codes true 70 0 run6_48Cuts = true := by decide +kernel

def run6_49Hard : List Nat := []

def run6_49Cuts : Marks := [([], []),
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

theorem run6_49Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 3 33 11 8 7 133119 0 6 1 64 130959 131062 [(1, 0), (1, 1), (1, 2), (1,
  3)] [(3, 7), (2, 7), (1, 8), (0, 3)] run6_49Hard run6_49Cuts 16 32 = true := by decide +kernel

theorem run6_49Table : hardAll true 70 0 run6_49Hard = true := by decide +kernel

theorem run6_49Codes : codes true 70 0 run6_49Cuts = true := by decide +kernel

def run6_50Hard : List Nat := []

def run6_50Cuts : Marks := [([], []),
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

theorem run6_50Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 0 33 11 8 7 133119 0 6 1 64 131062 131072 [(1, 0)] [(0, 10)]
  run6_50Hard run6_50Cuts 16 32 = true := by decide +kernel

theorem run6_50Table : hardAll true 70 0 run6_50Hard = true := by decide +kernel

theorem run6_50Codes : codes true 70 0 run6_50Cuts = true := by decide +kernel

def run7_0Hard : List Nat := []

def run7_0Cuts : Marks := [([], []),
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

theorem run7_0Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 2 33 11 7 7 198655 0 7 2 128 1 55 [(2, 0), (2, 1), (2, 2)] [(0, 12), (1,
  7), (2, 7)] run7_0Hard run7_0Cuts 0 16 = true := by decide +kernel

theorem run7_0Table : hardAll true 71 0 run7_0Hard = true := by decide +kernel

theorem run7_0Codes : codes true 71 0 run7_0Cuts = true := by decide +kernel

def run7_1Hard : List Nat := []

def run7_1Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(23, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run7_1Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 6 33 11 7 7 198655 0 7 2 128 55 703 [(2, 2), (2, 3), (2, 4), (2, 5), (2,
  6)] [(3, 7), (4, 7), (5, 7), (6, 4)] run7_1Hard run7_1Cuts 0 16 = true := by decide +kernel

theorem run7_1Table : hardAll true 71 0 run7_1Hard = true := by decide +kernel

theorem run7_1Codes : codes true 71 0 run7_1Cuts = true := by decide +kernel

def run7_2Hard : List Nat := []

def run7_2Cuts : Marks := [([], []),
  ([], []),
  ([(2, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(14, .cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell)))], [(2035474, 1101982776, 0)]),
  ([(13, .cols .cell .cell)], []),
  ([], []),
  ([(5, .cols .cell .cell), (6, .cols .cell .cell)], [(2624255, 1105338933, 3)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3803622, 1106753081, 5)]),
  ([], [(3933277, 1115646734, 13)])]

theorem run7_2Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 9 33 11 7 7 198655 0 7 2 128 703 4095 [(2, 3), (2, 4), (2, 5), (2, 6),
  (2, 7), (2, 8), (2, 9)] [(6, 3), (7, 7), (8, 7), (9, 1)] run7_2Hard run7_2Cuts 0 16 = true := by decide +kernel

theorem run7_2Table : hardAll true 71 0 run7_2Hard = true := by decide +kernel

theorem run7_2Codes : codes true 71 0 run7_2Cuts = true := by decide +kernel

def run7_3Hard : List Nat := []

def run7_3Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1186504, 1097020207, 5)]),
  ([], []),
  ([], [(1578126, 1099545704, 8)]),
  ([], []),
  ([], []),
  ([], [(2565631, 1094046332, 2)]),
  ([], []),
  ([], []),
  ([], [(3287801, 1093224413, 1)]),
  ([], [(3548544, 1094236622, 2)]),
  ([], [(3807297, 1098352318, 6)]),
  ([], [])]

theorem run7_3Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 10 33 11 7 7 198655 0 7 2 128 4095 12287 [(2, 9), (2, 10)] [(9, 6), (10,
  5)] run7_3Hard run7_3Cuts 0 16 = true := by decide +kernel

theorem run7_3Table : hardAll true 71 0 run7_3Hard = true := by decide +kernel

theorem run7_3Codes : codes true 71 0 run7_3Cuts = true := by decide +kernel

def run7_4Hard : List Nat := []

def run7_4Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1066063, 1090101505, 1), (1198990, 1089146924, 0)]),
  ([], []),
  ([], []),
  ([(3, .cols .cell .cell)], []),
  ([(2, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([], []),
  ([(1, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run7_4Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 11 33 11 7 7 198655 0 7 2 128 12287 20479 [(2, 8), (2, 9), (2, 10), (2,
  11)] [(10, 2), (11, 3)] run7_4Hard run7_4Cuts 0 16 = true := by decide +kernel

theorem run7_4Table : hardAll true 71 0 run7_4Hard = true := by decide +kernel

theorem run7_4Codes : codes true 71 0 run7_4Cuts = true := by decide +kernel

def run7_5Hard : List Nat := []

def run7_5Cuts : Marks := [([], [(27216, 1085728299, 1), (220620, 1086919790, 3)]),
  ([], []),
  ([], []),
  ([], [(1004535, 1088114573, 4)]),
  ([], []),
  ([], []),
  ([], [(1791895, 1087894343, 4)]),
  ([], []),
  ([], [(2250329, 1088117343, 4)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run7_5Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 11 33 11 7 7 198655 0 7 2 128 20479 30719 [(2, 11)] [(11, 5)] run7_5Hard
  run7_5Cuts 0 16 = true := by decide +kernel

theorem run7_5Table : hardAll true 71 0 run7_5Hard = true := by decide +kernel

theorem run7_5Codes : codes true 71 0 run7_5Cuts = true := by decide +kernel

def run7_6Hard : List Nat := []

def run7_6Cuts : Marks := [([(1, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols .cell (.rows (.cols .cell .cell) .cell)))))], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(2200995, 1082620712, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run7_6Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 11 33 11 7 7 198655 0 7 2 128 30719 38911 [(1, 6), (1, 7), (2, 7), (2,
  8), (2, 9), (2, 10), (2, 11)] [(11, 4)] run7_6Hard run7_6Cuts 0 16 = true := by decide +kernel

theorem run7_6Table : hardAll true 71 0 run7_6Hard = true := by decide +kernel

theorem run7_6Codes : codes true 71 0 run7_6Cuts = true := by decide +kernel

def run7_7Hard : List Nat := []

def run7_7Cuts : Marks := [([], []),
  ([], []),
  ([(3, .cols .cell .cell)], [(629912, 1081199698, 3)]),
  ([], []),
  ([], [(1095649, 1075452281, 0)]),
  ([], []),
  ([], []),
  ([(3, .cols .cell .cell)], []),
  ([(4, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([], []),
  ([(3, .cols .cell .cell)], []),
  ([], []),
  ([(4, .cols .cell .cell)], []),
  ([], [(3844398, 1080007353, 1), (3846812, 1077870170, 0)]),
  ([], [])]

theorem run7_7Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 11 33 11 7 7 198655 0 7 2 128 38911 47103 [(2, 9), (2, 10), (2, 11)]
  [(11, 4)] run7_7Hard run7_7Cuts 0 16 = true := by decide +kernel

theorem run7_7Table : hardAll true 71 0 run7_7Hard = true := by decide +kernel

theorem run7_7Codes : codes true 71 0 run7_7Cuts = true := by decide +kernel

def run7_8Hard : List Nat := [702858]

def run7_8Cuts : Marks := [([(2, .cols .cell .cell)], []),
  ([(1, .cols .cell (.cols .cell .cell))], [(510410, 1063853491, 0)]),
  ([(1, .cols .cell (.cols (.cols .cell .cell) .cell)), (2, .cols .cell .cell), (3, .cols .cell .cell)], [(639347, 1071004912, 1), (639915, 1069473810,
  1)]),
  ([(2, .cols (.cols .cell .cell) .cell), (3, .cols .cell .cell)], []),
  ([(1, .cols (.cols .cell (.cols .cell (.cols (.rows .cell (.cols (.rows .cell .cell) .cell)) .cell))) .cell), (2, .cols .cell .cell)], []),
  ([], []),
  ([], [(1624435, 1065876272, 0), (1755864, 1064222991, 0)]),
  ([], []),
  ([(3, .cols .cell .cell)], [(2343252, 1072531493, 1)]),
  ([(3, .cols .cell .cell)], [(2541110, 1069199714, 1)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))), (3, .cols .cell .cell)], []),
  ([(3, .cols .cell (.cols .cell .cell))], [(3065917, 1067999394, 0)]),
  ([(1, .cols .cell .cell)], [(3262316, 1068794365, 1)]),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([(2, .cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols .cell .cell)) .cell)], [(3720145, 1071822765, 1)]),
  ([], [])]

theorem run7_8Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 11 33 11 7 7 198655 0 7 2 128 47103 52223 [(0, 5), (1, 5), (1, 6), (2,
  6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11)] [(11, 2), (10, 1)] run7_8Hard run7_8Cuts 0 16 = true := by decide +kernel

theorem run7_8Table : hardAll true 71 0 run7_8Hard = true := by decide +kernel

theorem run7_8Codes : codes true 71 0 run7_8Cuts = true := by decide +kernel

end AsIf.Digamma
