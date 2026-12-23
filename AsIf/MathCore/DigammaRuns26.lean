import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run7, run8. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run7_49Hard : List Nat := [5168598, 6938344, 7791140]

def run7_49Cuts : Marks := [([(6, .cols .cell (.cols .cell (.cols .cell .cell)))], []),
  ([(5, .cols (.cols .cell .cell) .cell), (6, .cols (.cols .cell .cell) .cell)], []),
  ([(5, .cols (.cols (.cols .cell .cell) .cell) .cell), (6, .cols (.cols .cell .cell) .cell)], [(4776991, 3227584957, 3), (4778041, 3232034005, 1),
  (4908974, 3231494317, 2)]),
  ([(6, .cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))], []),
  ([(5, .cols (.cols (.cols .cell .cell) .cell) .cell), (6, .cols .cell (.cols .cell .cell))], []),
  ([(6, .cols .cell .cell)], []),
  ([(5, .cols .cell .cell), (6, .cols (.cols .cell .cell) .cell)], []),
  ([(5, .cols .cell .cell), (6, .cols .cell .cell)], [(6285806, 3233600296, 1)]),
  ([(6, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell), (5, .cols .cell .cell)], [(6612360, 3229168483, 3)]),
  ([(5, .cols .cell .cell), (6, .cols .cell .cell)], []),
  ([(5, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell), (6, .cols .cell (.cols .cell .cell))], []),
  ([(6, .cols .cell .cell)], [(7464040, 3227221464, 3)]),
  ([(2, .cols .cell .cell), (6, .cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell .cell)))], [(7660241, 3224962313, 4)]),
  ([(5, .cols .cell (.cols .cell .cell)), (6, .cols .cell (.cols .cell .cell))], []),
  ([(5, .cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) (.cols .cell .cell)), (6, .cols .cell .cell)], [])]

theorem run7_49Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 10 33 11 7 7 198655 0 7 2 128 56319 60415 [(2, 5), (2, 6), (2, 7), (2,
  8), (2, 9), (2, 10)] [(10, 2), (9, 4)] run7_49Hard run7_49Cuts 16 32 = true := by decide +kernel

theorem run7_49Table : hardAll true 71 0 run7_49Hard = true := by decide +kernel

theorem run7_49Codes : codes true 71 0 run7_49Cuts = true := by decide +kernel

def run7_50Hard : List Nat := []

def run7_50Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(11, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], [(6223901, 3252131695, 7)]),
  ([], [(6487030, 3261569970, 1)]),
  ([(7, .cols .cell (.cols .cell .cell))], [(6814738, 3262027084, 0)]),
  ([], [(6876237, 3236510436, 16)]),
  ([], []),
  ([(15, .cols .cell .cell)], [(7467796, 3244455869, 12), (7533533, 3245806078, 12)]),
  ([(16, .cols .cell .cell)], []),
  ([(15, .cols .cell .cell)], [(8058422, 3248749765, 9)]),
  ([], [])]

theorem run7_50Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 9 33 11 7 7 198655 0 7 2 128 60415 64639 [(2, 5), (2, 6), (2, 7), (2,
  8), (2, 9)] [(9, 3), (8, 7), (7, 7)] run7_50Hard run7_50Cuts 16 32 = true := by decide +kernel

theorem run7_50Table : hardAll true 71 0 run7_50Hard = true := by decide +kernel

theorem run7_50Codes : codes true 71 0 run7_50Cuts = true := by decide +kernel

def run7_51Hard : List Nat := []

def run7_51Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(6553363, 3280439863, 10)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(18, .cols .cell (.cols (.cols .cell .cell) .cell))], []),
  ([], [])]

theorem run7_51Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 6 33 11 7 7 198655 0 7 2 128 64639 65447 [(2, 3), (2, 4), (2, 5), (2,
  6)] [(6, 7), (5, 7), (4, 7), (3, 3)] run7_51Hard run7_51Cuts 16 32 = true := by decide +kernel

theorem run7_51Table : hardAll true 71 0 run7_51Hard = true := by decide +kernel

theorem run7_51Codes : codes true 71 0 run7_51Cuts = true := by decide +kernel

def run7_52Hard : List Nat := []

def run7_52Cuts : Marks := [([], []),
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

theorem run7_52Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 3 33 11 7 7 198655 0 7 2 128 65447 65530 [(2, 0), (2, 1), (2, 2), (2,
  3)] [(3, 4), (2, 7), (1, 8), (0, 7)] run7_52Hard run7_52Cuts 16 32 = true := by decide +kernel

theorem run7_52Table : hardAll true 71 0 run7_52Hard = true := by decide +kernel

theorem run7_52Codes : codes true 71 0 run7_52Cuts = true := by decide +kernel

def run7_53Hard : List Nat := []

def run7_53Cuts : Marks := [([], []),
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

theorem run7_53Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 0 33 11 7 7 198655 0 7 2 128 65530 65536 [(2, 0)] [(0, 6)] run7_53Hard
  run7_53Cuts 16 32 = true := by decide +kernel

theorem run7_53Table : hardAll true 71 0 run7_53Hard = true := by decide +kernel

theorem run7_53Codes : codes true 71 0 run7_53Cuts = true := by decide +kernel

def run8_0Hard : List Nat := []

def run8_0Cuts : Marks := [([], []),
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

theorem run8_0Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 2 33 11 7 7 231423 0 8 3 256 1 55 [(3, 0), (3, 1), (3, 2)] [(0, 12), (1,
  7), (2, 7)] run8_0Hard run8_0Cuts 0 16 = true := by decide +kernel

theorem run8_0Table : hardAll true 72 0 run8_0Hard = true := by decide +kernel

theorem run8_0Codes : codes true 72 0 run8_0Cuts = true := by decide +kernel

def run8_1Hard : List Nat := []

def run8_1Cuts : Marks := [([], []),
  ([(22, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1933587, 1123664912, 7)]),
  ([], []),
  ([(8, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell)], []),
  ([], []),
  ([], [(2916724, 1119603091, 4)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run8_1Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 6 33 11 7 7 231423 0 8 3 256 55 575 [(3, 1), (3, 2), (3, 3), (3, 4), (3,
  5), (3, 6)] [(3, 7), (4, 7), (5, 7), (6, 2)] run8_1Hard run8_1Cuts 0 16 = true := by decide +kernel

theorem run8_1Table : hardAll true 72 0 run8_1Hard = true := by decide +kernel

theorem run8_1Codes : codes true 72 0 run8_1Cuts = true := by decide +kernel

def run8_2Hard : List Nat := [3081265]

def run8_2Cuts : Marks := [([(9, .cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell)))], []),
  ([], []),
  ([], []),
  ([], [(983630, 1114934487, 15)]),
  ([], [(1214720, 1100832973, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(6, .cols .cell (.cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))) .cell))], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run8_2Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 8 33 11 7 7 231423 0 8 3 256 575 2815 [(3, 1), (3, 2), (3, 3), (3, 4),
  (3, 5), (3, 6), (3, 7), (3, 8)] [(6, 5), (7, 7), (8, 4)] run8_2Hard run8_2Cuts 0 16 = true := by decide +kernel

theorem run8_2Table : hardAll true 72 0 run8_2Hard = true := by decide +kernel

theorem run8_2Codes : codes true 72 0 run8_2Cuts = true := by decide +kernel

def run8_3Hard : List Nat := []

def run8_3Cuts : Marks := [([], [(170260, 1092626451, 1)]),
  ([], [(364115, 1096972209, 6)]),
  ([], [(658750, 1097802333, 7)]),
  ([], []),
  ([(9, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([], [(1642183, 1096815028, 6)]),
  ([], [(1873183, 1093932974, 3)]),
  ([], []),
  ([], [(2559855, 1096502289, 6), (2561767, 1093455784, 2)]),
  ([], []),
  ([(7, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], [(3705997, 1098683613, 8)]),
  ([], [])]

theorem run8_3Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 9 33 11 7 7 231423 0 8 3 256 2815 7167 [(3, 6), (3, 7), (3, 8), (3, 9)]
  [(8, 3), (9, 7)] run8_3Hard run8_3Cuts 0 16 = true := by decide +kernel

theorem run8_3Table : hardAll true 72 0 run8_3Hard = true := by decide +kernel

theorem run8_3Codes : codes true 72 0 run8_3Cuts = true := by decide +kernel

def run8_4Hard : List Nat := []

def run8_4Cuts : Marks := [([], []),
  ([(2, .cols .cell (.cols (.cols .cell .cell) .cell))], []),
  ([(1, .cols .cell .cell)], []),
  ([], []),
  ([(2, .cols .cell (.cols .cell (.cols .cell .cell)))], []),
  ([], []),
  ([(4, .cols .cell .cell)], []),
  ([(1, .cols (.cols .cell .cell) .cell)], [(1944308, 1089553700, 0)]),
  ([(2, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(3, .cols .cell .cell)], []),
  ([], []),
  ([], [(3942574, 1090426617, 0)])]

theorem run8_4Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 10 33 11 7 7 231423 0 8 3 256 7167 11263 [(3, 7), (3, 8), (3, 9), (3,
  10)] [(10, 4)] run8_4Hard run8_4Cuts 0 16 = true := by decide +kernel

theorem run8_4Table : hardAll true 72 0 run8_4Hard = true := by decide +kernel

theorem run8_4Codes : codes true 72 0 run8_4Cuts = true := by decide +kernel

def run8_5Hard : List Nat := []

def run8_5Cuts : Marks := [([], []),
  ([], []),
  ([], [(571679, 1086636032, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(2374273, 1086790933, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run8_5Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 11 33 11 7 7 231423 0 8 3 256 11263 16383 [(3, 10), (3, 11)] [(10, 3),
  (11, 1)] run8_5Hard run8_5Cuts 0 16 = true := by decide +kernel

theorem run8_5Table : hardAll true 72 0 run8_5Hard = true := by decide +kernel

theorem run8_5Codes : codes true 72 0 run8_5Cuts = true := by decide +kernel

def run8_6Hard : List Nat := []

def run8_6Cuts : Marks := [([], [(21296, 1081921356, 0), (213108, 1085354233, 3)]),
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
  ([], [(2932772, 1085979963, 3)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run8_6Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 11 33 11 7 7 231423 0 8 3 256 16383 21503 [(3, 10), (3, 11)] [(11, 1),
  (10, 3)] run8_6Hard run8_6Cuts 0 16 = true := by decide +kernel

theorem run8_6Table : hardAll true 72 0 run8_6Hard = true := by decide +kernel

theorem run8_6Codes : codes true 72 0 run8_6Cuts = true := by decide +kernel

def run8_7Hard : List Nat := []

def run8_7Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([(2, .cols .cell .cell)], []),
  ([(3, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([], [(1693328, 1081242182, 2)]),
  ([(3, .cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell))], [(1955522, 1081262119, 2), (2020991, 1081405771, 2), (2022825, 1077780014, 0)]),
  ([], []),
  ([], []),
  ([], [(2743443, 1078675984, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3725380, 1081229139, 1)]),
  ([(2, .cols .cell .cell)], [])]

theorem run8_7Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 10 33 11 7 7 231423 0 8 3 256 21503 24575 [(3, 7), (3, 8), (3, 9), (3,
  10)] [(10, 3)] run8_7Hard run8_7Cuts 0 16 = true := by decide +kernel

theorem run8_7Table : hardAll true 72 0 run8_7Hard = true := by decide +kernel

theorem run8_7Codes : codes true 72 0 run8_7Cuts = true := by decide +kernel

def run8_8Hard : List Nat := [516866]

def run8_8Cuts : Marks := [([(1, .cols .cell (.cols .cell (.cols (.cols (.rows (.cols .cell .cell) .cell) .cell) .cell))), (3, .cols .cell .cell)], []),
  ([(1, .cols .cell (.cols (.cols .cell .cell) (.cols (.cols (.rows (.cols .cell (.rows (.cols .cell .cell) .cell)) (.cols (.cols .cell (.rows (.cols
  .cell .cell) .cell)) .cell)) .cell) .cell)))], [(288717, 1064155043, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols (.cols (.rows .cell .cell) .cell) .cell)))), (3, .cols .cell .cell)], [(679958, 1075713354, 2)]),
  ([(3, .cols .cell (.cols .cell (.cols (.cols (.cols (.rows (.cols (.rows (.cols .cell (.rows .cell (.cols .cell .cell))) .cell) .cell) .cell) .cell)
  .cell) .cell)))], [(976134, 1070609905, 1)]),
  ([(3, .cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))], []),
  ([(3, .cols .cell .cell)], []),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([(1, .cell)], []),
  ([(1, .cols .cell .cell)], []),
  ([(1, .cols .cell .cell), (2, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([(1, .cols .cell .cell), (3, .cols .cell .cell)], [(2942202, 1072286113, 1)]),
  ([], []),
  ([], []),
  ([], [(3859399, 1074326252, 2), (3924935, 1074348604, 2)]),
  ([(1, .cols .cell .cell), (2, .cols (.cols (.cols .cell .cell) .cell) .cell)], [])]

theorem run8_8Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 10 33 11 7 7 231423 0 8 3 256 24575 26623 [(0, 2), (0, 3), (1, 2), (1,
  3), (1, 4), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10)] [(10, 1), (9, 2)] run8_8Hard run8_8Cuts 0 16 = true :=
  by decide +kernel

theorem run8_8Table : hardAll true 72 0 run8_8Hard = true := by decide +kernel

theorem run8_8Codes : codes true 72 0 run8_8Cuts = true := by decide +kernel

end AsIf.Digamma
