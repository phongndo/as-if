import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run5, run6. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run5_34Hard : List Nat := []

def run5_34Cuts : Marks := [([(5, .cols .cell .cell), (8, .cols .cell .cell)], [(4408471, 3211995650, 5), (4410910, 3215143316, 4)]),
  ([(7, .cols (.cols (.cols .cell .cell) .cell) .cell), (8, .cols .cell .cell)], []),
  ([(8, .cols (.cols (.cols .cell .cell) .cell) .cell)], []),
  ([(4, .cols .cell .cell), (8, .cols .cell .cell)], [(5190044, 3198508147, 7), (5190767, 3201146198, 7), (5194939, 3211081845, 5)]),
  ([(7, .cols .cell .cell), (8, .cols .cell .cell)], [(5460890, 3216181373, 3)]),
  ([(7, .cols .cell .cell), (8, .cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell)], [(5716369, 3204648149, 6)]),
  ([(4, .cols .cell .cell), (6, .cols .cell .cell), (7, .cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)), (8, .cols .cell (.cols .cell
  .cell))], [(5976459, 3196575317, 7), (5978565, 3204436733, 6)]),
  ([(5, .cols .cell (.cols .cell .cell)), (6, .cols .cell .cell), (7, .cols .cell .cell), (8, .cols .cell .cell)], []),
  ([(5, .cols .cell (.cols (.cols .cell .cell) .cell)), (7, .cols .cell .cell), (8, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell)], []),
  ([(2, .cols .cell (.cols .cell (.cols .cell .cell))), (6, .cols .cell .cell), (7, .cols .cell (.cols .cell .cell)), (8, .cols (.cols .cell .cell)
  .cell)], []),
  ([(6, .cols .cell .cell), (7, .cols .cell .cell), (8, .cols .cell .cell)], [(7031517, 3212432257, 4)]),
  ([(7, .cols .cell (.cols .cell (.cols .cell .cell))), (8, .cols (.cols (.cols .cell .cell) .cell) .cell)], []),
  ([(1, .cols (.cols .cell .cell) .cell), (6, .cols (.cols .cell .cell) .cell), (7, .cols .cell .cell), (8, .cols (.cols .cell (.cols .cell .cell))
  (.cols .cell .cell))], [(7555330, 3210808205, 4)]),
  ([(4, .cols (.cols .cell .cell) .cell), (5, .cols .cell (.cols .cell (.cols .cell .cell))), (7, .cols .cell .cell), (8, .cols (.cols .cell (.cols
  .cell .cell)) (.cols .cell .cell))], [(7813696, 3200914706, 6), (7819634, 3214196523, 3)]),
  ([(5, .cols .cell (.cols .cell (.cols .cell .cell))), (6, .cols (.cols .cell .cell) .cell), (7, .cols (.cols .cell .cell) .cell), (8, .cols (.cols
  .cell (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell))], [(8073226, 3182860880, 7)]),
  ([(5, .cols .cell (.cols .cell (.cols .cell .cell))), (7, .cols .cell .cell), (8, .cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols
  .cell .cell)) (.cols .cell .cell))], [(8336567, 3192903590, 7)])]

theorem run5_34Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 11 33 10 8 4 2048 0 5 0 32 208895 225279 [(0, 6), (0, 7), (0, 8), (0,
  9), (0, 10), (0, 11)] [(11, 8)] run5_34Hard run5_34Cuts 16 32 = true := by decide +kernel

theorem run5_34Table : hardAll true 69 0 run5_34Hard = true := by decide +kernel

theorem run5_34Codes : codes true 69 0 run5_34Cuts = true := by decide +kernel

def run5_35Hard : List Nat := [6804545]

def run5_35Cuts : Marks := [([], []),
  ([(4, .cols .cell (.cols (.cols .cell .cell) .cell)), (10, .cols .cell .cell)], []),
  ([], []),
  ([], [(5217659, 3234052533, 11)]),
  ([], [(5477337, 3232005590, 12), (5479369, 3233632575, 11)]),
  ([(14, .cols .cell .cell)], [(5735830, 3229496629, 14)]),
  ([(14, .cols (.cols .cell .cell) .cell)], [(6007635, 3237593756, 9)]),
  ([], [(6260600, 3229766624, 14)]),
  ([], []),
  ([(13, .cols .cell .cell)], [(6781583, 3226147017, 15), (6794800, 3238196462, 9)]),
  ([], []),
  ([], []),
  ([(13, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([(13, .cols .cell .cell)], [])]

theorem run5_35Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 11 33 10 8 4 2048 0 5 0 32 225279 252927 [(0, 7), (0, 8), (0, 9), (0,
  10), (0, 11)] [(11, 10), (10, 7)] run5_35Hard run5_35Cuts 16 32 = true := by decide +kernel

theorem run5_35Table : hardAll true 69 0 run5_35Hard = true := by decide +kernel

theorem run5_35Codes : codes true 69 0 run5_35Cuts = true := by decide +kernel

def run5_36Hard : List Nat := [4451125, 6023818]

def run5_36Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(21, .cols .cell .cell)], [(6020260, 3251020929, 24)]),
  ([], []),
  ([], []),
  ([], []),
  ([(15, .cols .cell (.cols .cell .cell))], []),
  ([(21, .cols .cell .cell)], [(7338321, 3272939076, 5)]),
  ([], []),
  ([], [(7855134, 3250736253, 24), (7857411, 3255231026, 21)]),
  ([], []),
  ([], [(8384131, 3260633813, 16)])]

theorem run5_36Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 10 33 10 8 4 2048 0 5 0 32 252927 261119 [(0, 6), (0, 7), (0, 8), (0,
  9), (0, 10)] [(10, 1), (9, 8), (8, 8), (7, 8)] run5_36Hard run5_36Cuts 16 32 = true := by decide +kernel

theorem run5_36Table : hardAll true 69 0 run5_36Hard = true := by decide +kernel

theorem run5_36Codes : codes true 69 0 run5_36Cuts = true := by decide +kernel

def run5_37Hard : List Nat := []

def run5_37Cuts : Marks := [([], []),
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

theorem run5_37Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 6 33 10 8 4 2048 0 5 0 32 261119 262047 [(0, 3), (0, 4), (0, 5), (0,
  6)] [(6, 8), (5, 8), (4, 8), (3, 4)] run5_37Hard run5_37Cuts 16 32 = true := by decide +kernel

theorem run5_37Table : hardAll true 69 0 run5_37Hard = true := by decide +kernel

theorem run5_37Codes : codes true 69 0 run5_37Cuts = true := by decide +kernel

def run5_38Hard : List Nat := []

def run5_38Cuts : Marks := [([], []),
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

theorem run5_38Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 3 33 10 8 4 2048 0 5 0 32 262047 262136 [(0, 0), (0, 1), (0, 2), (0,
  3)] [(3, 4), (2, 8), (1, 9), (0, 7)] run5_38Hard run5_38Cuts 16 32 = true := by decide +kernel

theorem run5_38Table : hardAll true 69 0 run5_38Hard = true := by decide +kernel

theorem run5_38Codes : codes true 69 0 run5_38Cuts = true := by decide +kernel

def run5_39Hard : List Nat := []

def run5_39Cuts : Marks := [([], []),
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

theorem run5_39Sweep : Plane.slim ⟨100, 578, 228, 125, 10, 18, 718, byParts⟩ 4 0 33 10 8 4 2048 0 5 0 32 262136 262144 [(0, 0)] [(0, 8)] run5_39Hard
  run5_39Cuts 16 32 = true := by decide +kernel

theorem run5_39Table : hardAll true 69 0 run5_39Hard = true := by decide +kernel

theorem run5_39Codes : codes true 69 0 run5_39Cuts = true := by decide +kernel

def run6_0Hard : List Nat := []

def run6_0Cuts : Marks := [([], []),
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

theorem run6_0Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 2 33 11 8 7 133119 0 6 1 64 1 51 [(1, 0), (1, 1), (1, 2)] [(0, 12), (1,
  7), (2, 6)] run6_0Hard run6_0Cuts 0 16 = true := by decide +kernel

theorem run6_0Table : hardAll true 70 0 run6_0Hard = true := by decide +kernel

theorem run6_0Codes : codes true 70 0 run6_0Cuts = true := by decide +kernel

def run6_1Hard : List Nat := []

def run6_1Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1835239, 1141829936, 8)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run6_1Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 6 33 11 8 7 133119 0 6 1 64 51 575 [(1, 2), (1, 3), (1, 4), (1, 5), (1,
  6)] [(2, 1), (3, 7), (4, 7), (5, 7), (6, 2)] run6_1Hard run6_1Cuts 0 16 = true := by decide +kernel

theorem run6_1Table : hardAll true 70 0 run6_1Hard = true := by decide +kernel

theorem run6_1Codes : codes true 70 0 run6_1Cuts = true := by decide +kernel

def run6_2Hard : List Nat := []

def run6_2Cuts : Marks := [([(8, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(21, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(1, .cols .cell .cell)], [(2624032, 1113309791, 5)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run6_2Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 9 33 11 8 7 133119 0 6 1 64 575 4607 [(1, 5), (1, 6), (1, 7), (1, 8),
  (1, 9)] [(6, 5), (7, 7), (8, 7), (9, 2)] run6_2Hard run6_2Cuts 0 16 = true := by decide +kernel

theorem run6_2Table : hardAll true 70 0 run6_2Hard = true := by decide +kernel

theorem run6_2Codes : codes true 70 0 run6_2Cuts = true := by decide +kernel

def run6_3Hard : List Nat := [2888969]

def run6_3Cuts : Marks := [([(10, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(6150, 1103796810, 9)]),
  ([], []),
  ([], []),
  ([(4, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([], [(1322357, 1098154530, 3)]),
  ([(13, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(4, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run6_3Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 11 33 11 8 7 133119 0 6 1 64 4607 16383 [(1, 6), (1, 7), (1, 8), (1, 9),
  (1, 10), (1, 11)] [(9, 5), (10, 7), (11, 1)] run6_3Hard run6_3Cuts 0 16 = true := by decide +kernel

theorem run6_3Table : hardAll true 70 0 run6_3Hard = true := by decide +kernel

theorem run6_3Codes : codes true 70 0 run6_3Cuts = true := by decide +kernel

def run6_4Hard : List Nat := []

def run6_4Cuts : Marks := [([(6, .cols (.cols .cell .cell) .cell)], []),
  ([(7, .cols .cell (.cols .cell (.cols .cell .cell)))], []),
  ([], []),
  ([], []),
  ([], []),
  ([(1, .cols .cell .cell)], []),
  ([], []),
  ([], [(1862676, 1090925252, 2)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3164317, 1093730606, 6)]),
  ([], []),
  ([], []),
  ([], [])]

theorem run6_4Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 11 33 11 8 7 133119 0 6 1 64 16383 32767 [(1, 8), (1, 9), (1, 10), (1,
  11)] [(11, 8)] run6_4Hard run6_4Cuts 0 16 = true := by decide +kernel

theorem run6_4Table : hardAll true 70 0 run6_4Hard = true := by decide +kernel

theorem run6_4Codes : codes true 70 0 run6_4Cuts = true := by decide +kernel

def run6_5Hard : List Nat := []

def run6_5Cuts : Marks := [([], []),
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
  ([], [(3835105, 1089469725, 8)]),
  ([], [])]

theorem run6_5Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 11 33 11 8 7 133119 0 6 1 64 32767 51199 [(1, 11)] [(11, 9)] run6_5Hard
  run6_5Cuts 0 16 = true := by decide +kernel

theorem run6_5Table : hardAll true 70 0 run6_5Hard = true := by decide +kernel

theorem run6_5Codes : codes true 70 0 run6_5Cuts = true := by decide +kernel

def run6_6Hard : List Nat := []

def run6_6Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1510519, 1082319830, 0)]),
  ([], []),
  ([], []),
  ([], [(2281961, 1084895631, 7)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run6_6Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 11 33 11 8 7 133119 0 6 1 64 51199 69631 [(1, 11)] [(11, 9)] run6_6Hard
  run6_6Cuts 0 16 = true := by decide +kernel

theorem run6_6Table : hardAll true 70 0 run6_6Hard = true := by decide +kernel

theorem run6_6Codes : codes true 70 0 run6_6Cuts = true := by decide +kernel

end AsIf.Digamma
