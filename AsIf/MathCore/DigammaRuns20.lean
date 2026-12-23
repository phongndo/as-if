import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run6. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run6_19Hard : List Nat := []

def run6_19Cuts : Marks := [([(1, .cols .cell .cell), (2, .cols (.cols .cell .cell) .cell)], [(108056, 3211589981, 1)]),
  ([(1, .cols .cell .cell), (2, .cols (.cols .cell .cell) .cell)], [(502633, 3215141675, 0)]),
  ([(1, .cols .cell .cell), (2, .cols .cell .cell)], []),
  ([(1, .cols .cell (.cols .cell .cell)), (2, .cols .cell .cell)], [(893711, 3206648148, 1)]),
  ([(2, .cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell))], []),
  ([(1, .cols .cell (.cols .cell .cell)), (2, .cols .cell .cell)], [(1549983, 3209602985, 1)]),
  ([(1, .cols .cell .cell), (2, .cols (.cols .cell .cell) (.cols .cell .cell))], [(1810631, 3200753542, 1), (1811292, 3205411942, 1), (1811948,
  3208343128, 1)]),
  ([(1, .cols .cell .cell), (2, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols .cell .cell), (2, .cols (.cols (.cols .cell .cell) (.cols .cell (.cols .cell (.cols .cell .cell)))) .cell)], []),
  ([(1, .cols (.cols .cell (.cols (.cols .cell (.cols (.rows .cell (.cols .cell (.cols .cell .cell))) .cell)) .cell)) .cell), (2, .cols (.cols .cell
  .cell) .cell)], [(2598471, 3207523215, 1)]),
  ([(1, .cols .cell .cell), (2, .cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols .cell .cell)))], [(2728442, 3200458092, 1), (2728494,
  3200900394, 1)]),
  ([(1, .cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))) (.cols (.cols (.cols .cell .cell) .cell) .cell)), (2, .cols (.cols (.cols
  .cell (.cols .cell .cell)) (.cols .cell (.cols .cell (.cols .cell .cell)))) .cell)], []),
  ([(1, .cols .cell .cell), (2, .cols (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell) .cell)], [(3384186, 3201854027, 1)]),
  ([(1, .cols .cell (.cols .cell .cell)), (2, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols .cell .cell))], [(3648415, 3212674378, 0)]),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols (.cols (.cols (.cols .cell .cell) (.cols .cell (.cols .cell (.rows .cell (.cols .cell .cell)))))
  .cell) (.cols .cell (.cols .cell .cell)))], []),
  ([(1, .cols (.cols .cell .cell) (.cols (.cols .cell (.cols .cell .cell)) .cell)), (2, .cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell)
  .cell) (.cols .cell .cell))], [])]

theorem run6_19Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 11 33 11 8 7 133119 0 6 1 64 106495 110591 [(0, 4), (0, 5), (0, 6), (1,
  6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11)] [(11, 2)] run6_19Hard run6_19Cuts 0 16 = true := by decide +kernel

theorem run6_19Table : hardAll true 70 0 run6_19Hard = true := by decide +kernel

theorem run6_19Codes : codes true 70 0 run6_19Cuts = true := by decide +kernel

def run6_20Hard : List Nat := [3005478]

def run6_20Cuts : Marks := [([(7, .cols .cell .cell), (9, .cols (.cols .cell .cell) (.cols .cell .cell))], [(114095, 3225879412, 7)]),
  ([], []),
  ([], []),
  ([(2, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(1034091, 3230453393, 6)]),
  ([(8, .cols .cell .cell)], [(1295518, 3229311203, 6)]),
  ([], []),
  ([(8, .cols (.cols .cell .cell) .cell)], [(1688384, 3228293780, 6)]),
  ([(9, .cols .cell (.cols (.cols .cell .cell) .cell))], [(1946356, 3219286301, 8)]),
  ([(9, .cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell)))], [(2347315, 3234282145, 3)]),
  ([], [(2481092, 3239546851, 1)]),
  ([(9, .cols .cell .cell)], [(2735243, 3224180600, 7)]),
  ([], [(3127175, 3221692694, 8)]),
  ([(8, .cols .cell .cell)], [(3261688, 3228765787, 6)]),
  ([(7, .cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))), (9, .cols .cell .cell)], [(3530196, 3240359100, 0)]),
  ([], []),
  ([(7, .cols .cell .cell)], [])]

theorem run6_20Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 11 33 11 8 7 133119 0 6 1 64 110591 122879 [(1, 7), (1, 8), (1, 9), (1,
  10), (1, 11)] [(11, 3), (10, 6)] run6_20Hard run6_20Cuts 0 16 = true := by decide +kernel

theorem run6_20Table : hardAll true 70 0 run6_20Hard = true := by decide +kernel

theorem run6_20Codes : codes true 70 0 run6_20Cuts = true := by decide +kernel

def run6_21Hard : List Nat := [1433984, 1565046]

def run6_21Cuts : Marks := [([], [(258488, 3254550580, 10)]),
  ([], []),
  ([], []),
  ([(15, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([(15, .cols (.cols .cell .cell) .cell), (18, .cols (.cols .cell (.cols .cell .cell)) .cell)], [(1433999, 3242511340, 17)]),
  ([], []),
  ([], [(2091114, 3247003871, 14)]),
  ([], [(2354797, 3250904464, 11)]),
  ([], [(2488938, 3266209137, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3531033, 3242043477, 17)]),
  ([], [(3925706, 3245970093, 15)]),
  ([], [])]

theorem run6_21Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 10 33 11 8 7 133119 0 6 1 64 122879 129663 [(1, 7), (1, 8), (1, 9), (1,
  10)] [(10, 1), (9, 7), (8, 7), (7, 3)] run6_21Hard run6_21Cuts 0 16 = true := by decide +kernel

theorem run6_21Table : hardAll true 70 0 run6_21Hard = true := by decide +kernel

theorem run6_21Codes : codes true 70 0 run6_21Cuts = true := by decide +kernel

def run6_22Hard : List Nat := []

def run6_22Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1703796, 3295213564, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3014050, 3277049274, 15)]),
  ([], []),
  ([], []),
  ([], [(3800081, 3271242248, 20)]),
  ([], [(4062012, 3268260189, 22)])]

theorem run6_22Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 7 33 11 8 7 133119 0 6 1 64 129663 130943 [(1, 4), (1, 5), (1, 6), (1,
  7)] [(7, 4), (6, 7), (5, 7), (4, 6)] run6_22Hard run6_22Cuts 0 16 = true := by decide +kernel

theorem run6_22Table : hardAll true 70 0 run6_22Hard = true := by decide +kernel

theorem run6_22Codes : codes true 70 0 run6_22Cuts = true := by decide +kernel

def run6_23Hard : List Nat := []

def run6_23Cuts : Marks := [([], []),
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

theorem run6_23Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 4 33 11 8 7 133119 0 6 1 64 130943 131061 [(1, 0), (1, 1), (1, 2), (1,
  3), (1, 4)] [(4, 1), (3, 7), (2, 7), (1, 8), (0, 2)] run6_23Hard run6_23Cuts 0 16 = true := by decide +kernel

theorem run6_23Table : hardAll true 70 0 run6_23Hard = true := by decide +kernel

theorem run6_23Codes : codes true 70 0 run6_23Cuts = true := by decide +kernel

def run6_24Hard : List Nat := []

def run6_24Cuts : Marks := [([], []),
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

theorem run6_24Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 0 33 11 8 7 133119 0 6 1 64 131061 131072 [(1, 0)] [(0, 11)]
  run6_24Hard run6_24Cuts 0 16 = true := by decide +kernel

theorem run6_24Table : hardAll true 70 0 run6_24Hard = true := by decide +kernel

theorem run6_24Codes : codes true 70 0 run6_24Cuts = true := by decide +kernel

def run6_25Hard : List Nat := []

def run6_25Cuts : Marks := [([], []),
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

theorem run6_25Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 2 33 11 8 7 133119 0 6 1 64 1 51 [(1, 0), (1, 1), (1, 2)] [(0, 12), (1,
  7), (2, 6)] run6_25Hard run6_25Cuts 16 32 = true := by decide +kernel

theorem run6_25Table : hardAll true 70 0 run6_25Hard = true := by decide +kernel

theorem run6_25Codes : codes true 70 0 run6_25Cuts = true := by decide +kernel

def run6_26Hard : List Nat := []

def run6_26Cuts : Marks := [([], []),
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

theorem run6_26Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 6 33 11 8 7 133119 0 6 1 64 51 575 [(1, 2), (1, 3), (1, 4), (1, 5), (1,
  6)] [(2, 1), (3, 7), (4, 7), (5, 7), (6, 2)] run6_26Hard run6_26Cuts 16 32 = true := by decide +kernel

theorem run6_26Table : hardAll true 70 0 run6_26Hard = true := by decide +kernel

theorem run6_26Codes : codes true 70 0 run6_26Cuts = true := by decide +kernel

def run6_27Hard : List Nat := [6555467]

def run6_27Cuts : Marks := [([], []),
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
  ([(17, .cols .cell .cell), (21, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run6_27Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 9 33 11 8 7 133119 0 6 1 64 575 4607 [(1, 5), (1, 6), (1, 7), (1, 8),
  (1, 9)] [(6, 5), (7, 7), (8, 7), (9, 2)] run6_27Hard run6_27Cuts 16 32 = true := by decide +kernel

theorem run6_27Table : hardAll true 70 0 run6_27Hard = true := by decide +kernel

theorem run6_27Codes : codes true 70 0 run6_27Cuts = true := by decide +kernel

def run6_28Hard : List Nat := []

def run6_28Cuts : Marks := [([], [(4210165, 1095166955, 0)]),
  ([], []),
  ([], []),
  ([(4, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([], []),
  ([(13, .cols (.cols .cell .cell) .cell)], []),
  ([], [(6034802, 1105430904, 11)]),
  ([], []),
  ([(9, .cols .cell .cell)], []),
  ([], []),
  ([(4, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(8134150, 1101896456, 7)])]

theorem run6_28Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 11 33 11 8 7 133119 0 6 1 64 4607 16383 [(1, 6), (1, 7), (1, 8), (1,
  9), (1, 10), (1, 11)] [(9, 5), (10, 7), (11, 1)] run6_28Hard run6_28Cuts 16 32 = true := by decide +kernel

theorem run6_28Table : hardAll true 70 0 run6_28Hard = true := by decide +kernel

theorem run6_28Codes : codes true 70 0 run6_28Cuts = true := by decide +kernel

def run6_29Hard : List Nat := [4997329]

def run6_29Cuts : Marks := [([], [(4220147, 1091544099, 3)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(5396649, 1092463059, 4)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(6843507, 1091318571, 2)]),
  ([], []),
  ([], []),
  ([], [(7750068, 1094905324, 7)]),
  ([], []),
  ([], [])]

theorem run6_29Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 11 33 11 8 7 133119 0 6 1 64 16383 32767 [(1, 11)] [(11, 8)]
  run6_29Hard run6_29Cuts 16 32 = true := by decide +kernel

theorem run6_29Table : hardAll true 70 0 run6_29Hard = true := by decide +kernel

theorem run6_29Codes : codes true 70 0 run6_29Cuts = true := by decide +kernel

def run6_30Hard : List Nat := []

def run6_30Cuts : Marks := [([], []),
  ([], []),
  ([], [(4882626, 1089963397, 7)]),
  ([], []),
  ([], []),
  ([(8, .cols .cell .cell)], []),
  ([], [(5947170, 1086367203, 0)]),
  ([], []),
  ([(8, .cols .cell .cell)], [(6467035, 1087305236, 2)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(8294374, 1089327517, 6)])]

theorem run6_30Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 11 33 11 8 7 133119 0 6 1 64 32767 49151 [(1, 10), (1, 11)] [(11, 8)]
  run6_30Hard run6_30Cuts 16 32 = true := by decide +kernel

theorem run6_30Table : hardAll true 70 0 run6_30Hard = true := by decide +kernel

theorem run6_30Codes : codes true 70 0 run6_30Cuts = true := by decide +kernel

def run6_31Hard : List Nat := []

def run6_31Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([(4, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7131410, 1085714174, 5)]),
  ([(2, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run6_31Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 11 33 11 8 7 133119 0 6 1 64 49151 65535 [(1, 10), (1, 11)] [(11, 8)]
  run6_31Hard run6_31Cuts 16 32 = true := by decide +kernel

theorem run6_31Table : hardAll true 70 0 run6_31Hard = true := by decide +kernel

theorem run6_31Codes : codes true 70 0 run6_31Cuts = true := by decide +kernel

end AsIf.Digamma
