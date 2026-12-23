import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run7. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run7_24Hard : List Nat := [1303168]

def run7_24Cuts : Marks := [([(4, .cols .cell (.cols .cell .cell))], [(187208, 3218000967, 3)]),
  ([(4, .cols .cell .cell)], [(320204, 3227493408, 1), (383979, 3218914896, 3), (516812, 3227400119, 1)]),
  ([(2, .cols .cell .cell), (3, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([(4, .cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell)], [(842703, 3218296752, 3)]),
  ([(2, .cols .cell .cell), (4, .cols .cell .cell)], [(1105935, 3223828488, 1)]),
  ([(2, .cols .cell (.cols .cell .cell)), (4, .cols (.cols .cell .cell) .cell)], [(1434649, 3228776089, 0)]),
  ([(2, .cols (.cols .cell .cell) .cell), (3, .cols .cell .cell), (4, .cols (.cols .cell (.cols (.cols (.cols (.rows (.cols .cell .cell) .cell) .cell)
  .cell) .cell)) .cell)], [(1631184, 3228288232, 1), (1825640, 3216753269, 3)]),
  ([(2, .cols (.cols .cell .cell) .cell), (4, .cols .cell (.cols .cell .cell))], []),
  ([(2, .cols (.cols .cell .cell) .cell), (3, .cols .cell .cell), (4, .cols .cell (.cols .cell .cell))], [(2219594, 3221501708, 2)]),
  ([(3, .cols .cell (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell)), (4, .cols .cell .cell)], []),
  ([(3, .cols .cell (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell) .cell)), (4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([(3, .cols .cell .cell), (4, .cols .cell .cell)], [(3398602, 3216218706, 3)]),
  ([(3, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([(3, .cols (.cols .cell .cell) .cell), (4, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell), (3, .cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))), (4, .cols (.cols .cell .cell) .cell)], [(4054694,
  3221169826, 2), (4184642, 3213100447, 3)])]

theorem run7_24Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 10 33 11 7 7 198655 0 7 2 128 55295 58879 [(1, 4), (1, 5), (2, 4), (2,
  5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10)] [(10, 3), (9, 1)] run7_24Hard run7_24Cuts 0 16 = true := by decide +kernel

theorem run7_24Table : hardAll true 71 0 run7_24Hard = true := by decide +kernel

theorem run7_24Codes : codes true 71 0 run7_24Cuts = true := by decide +kernel

def run7_25Hard : List Nat := []

def run7_25Cuts : Marks := [([(8, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([(1, .cols .cell .cell), (12, .cols .cell (.cols .cell .cell)), (15, .cols .cell .cell)], [(1174039, 3234678075, 12), (1239704, 3235254359, 12)]),
  ([], []),
  ([(15, .cols .cell .cell)], [(1636350, 3252070544, 3)]),
  ([], [(1896368, 3240544718, 10), (1961923, 3240614298, 10)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(15, .cols (.cols .cell .cell) .cell)], [(3401299, 3230543419, 14)]),
  ([], []),
  ([], []),
  ([(6, .cols .cell .cell), (15, .cols (.cols .cell .cell) .cell)], [(3994512, 3245530098, 7)])]

theorem run7_25Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 9 33 11 7 7 198655 0 7 2 128 58879 63999 [(2, 6), (2, 7), (2, 8), (2,
  9)] [(9, 6), (8, 7), (7, 2)] run7_25Hard run7_25Cuts 0 16 = true := by decide +kernel

theorem run7_25Table : hardAll true 71 0 run7_25Hard = true := by decide +kernel

theorem run7_25Codes : codes true 71 0 run7_25Cuts = true := by decide +kernel

def run7_26Hard : List Nat := []

def run7_26Cuts : Marks := [([], []),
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
  ([(12, .cols (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))) .cell)], []),
  ([], [])]

theorem run7_26Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 7 33 11 7 7 198655 0 7 2 128 63999 65375 [(2, 1), (2, 2), (2, 3), (2,
  4), (2, 5), (2, 6), (2, 7)] [(7, 5), (6, 7), (5, 7), (4, 4)] run7_26Hard run7_26Cuts 0 16 = true := by decide +kernel

theorem run7_26Table : hardAll true 71 0 run7_26Hard = true := by decide +kernel

theorem run7_26Codes : codes true 71 0 run7_26Cuts = true := by decide +kernel

def run7_27Hard : List Nat := []

def run7_27Cuts : Marks := [([], []),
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

theorem run7_27Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 4 33 11 7 7 198655 0 7 2 128 65375 65524 [(2, 0), (2, 1), (2, 2), (2,
  3), (2, 4)] [(4, 3), (3, 7), (2, 7), (1, 8), (0, 1)] run7_27Hard run7_27Cuts 0 16 = true := by decide +kernel

theorem run7_27Table : hardAll true 71 0 run7_27Hard = true := by decide +kernel

theorem run7_27Codes : codes true 71 0 run7_27Cuts = true := by decide +kernel

def run7_28Hard : List Nat := []

def run7_28Cuts : Marks := [([], []),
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

theorem run7_28Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 0 33 11 7 7 198655 0 7 2 128 65524 65536 [(2, 0)] [(0, 12)] run7_28Hard
  run7_28Cuts 0 16 = true := by decide +kernel

theorem run7_28Table : hardAll true 71 0 run7_28Hard = true := by decide +kernel

theorem run7_28Codes : codes true 71 0 run7_28Cuts = true := by decide +kernel

def run7_29Hard : List Nat := []

def run7_29Cuts : Marks := [([], []),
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

theorem run7_29Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 2 33 11 7 7 198655 0 7 2 128 1 55 [(2, 0), (2, 1), (2, 2)] [(0, 12),
  (1, 7), (2, 7)] run7_29Hard run7_29Cuts 16 32 = true := by decide +kernel

theorem run7_29Table : hardAll true 71 0 run7_29Hard = true := by decide +kernel

theorem run7_29Codes : codes true 71 0 run7_29Cuts = true := by decide +kernel

def run7_30Hard : List Nat := []

def run7_30Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(5440108, 1121848704, 0)]),
  ([(8, .cols .cell .cell)], []),
  ([(9, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([(3, .cols .cell .cell)], []),
  ([], [(6881843, 1123264748, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(2, .cols .cell .cell)], [])]

theorem run7_30Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 6 33 11 7 7 198655 0 7 2 128 55 639 [(2, 3), (2, 4), (2, 5), (2, 6)]
  [(3, 7), (4, 7), (5, 7), (6, 3)] run7_30Hard run7_30Cuts 16 32 = true := by decide +kernel

theorem run7_30Table : hardAll true 71 0 run7_30Hard = true := by decide +kernel

theorem run7_30Codes : codes true 71 0 run7_30Cuts = true := by decide +kernel

def run7_31Hard : List Nat := []

def run7_31Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [(5047533, 1113911112, 12), (5180268, 1104990178, 3)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(6031241, 1109202887, 7)]),
  ([(1, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([(14, .cols .cell .cell)], []),
  ([], [(7603794, 1110945927, 9)]),
  ([], []),
  ([], [])]

theorem run7_31Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 9 33 11 7 7 198655 0 7 2 128 639 4095 [(2, 6), (2, 7), (2, 8), (2, 9)]
  [(6, 4), (7, 7), (8, 7), (9, 1)] run7_31Hard run7_31Cuts 16 32 = true := by decide +kernel

theorem run7_31Table : hardAll true 71 0 run7_31Hard = true := by decide +kernel

theorem run7_31Codes : codes true 71 0 run7_31Cuts = true := by decide +kernel

def run7_32Hard : List Nat := []

def run7_32Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(6, .cols (.cols .cell .cell) .cell)], []),
  ([(7, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([(6, .cols .cell .cell)], [(6626507, 1096762594, 3), (6629443, 1093946792, 0)]),
  ([], []),
  ([], []),
  ([], [(7546427, 1094391740, 1)]),
  ([], []),
  ([], []),
  ([], [])]

theorem run7_32Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 10 33 11 7 7 198655 0 7 2 128 4095 11263 [(2, 7), (2, 8), (2, 9), (2,
  10)] [(9, 6), (10, 4)] run7_32Hard run7_32Cuts 16 32 = true := by decide +kernel

theorem run7_32Table : hardAll true 71 0 run7_32Hard = true := by decide +kernel

theorem run7_32Codes : codes true 71 0 run7_32Cuts = true := by decide +kernel

def run7_33Hard : List Nat := [4669128]

def run7_33Cuts : Marks := [([(2, .cols .cell .cell)], []),
  ([], []),
  ([], [(4865048, 1091326558, 2)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(6043130, 1092013073, 3)]),
  ([], []),
  ([(2, .cols .cell (.cols .cell (.cols .cell .cell)))], []),
  ([(2, .cols .cell .cell)], []),
  ([], []),
  ([(2, .cols .cell .cell)], [(7359738, 1090007518, 0)]),
  ([], []),
  ([], []),
  ([], [])]

theorem run7_33Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 11 33 11 7 7 198655 0 7 2 128 11263 20479 [(2, 8), (2, 9), (2, 10), (2,
  11)] [(10, 3), (11, 3)] run7_33Hard run7_33Cuts 16 32 = true := by decide +kernel

theorem run7_33Table : hardAll true 71 0 run7_33Hard = true := by decide +kernel

theorem run7_33Codes : codes true 71 0 run7_33Cuts = true := by decide +kernel

def run7_34Hard : List Nat := []

def run7_34Cuts : Marks := [([], []),
  ([], [(4478313, 1088615271, 4)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(6777628, 1086890771, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([(5, .cols .cell .cell)], []),
  ([(5, .cols .cell .cell)], []),
  ([], [])]

theorem run7_34Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 11 33 11 7 7 198655 0 7 2 128 20479 30719 [(2, 10), (2, 11)] [(11, 5)]
  run7_34Hard run7_34Cuts 16 32 = true := by decide +kernel

theorem run7_34Table : hardAll true 71 0 run7_34Hard = true := by decide +kernel

theorem run7_34Codes : codes true 71 0 run7_34Cuts = true := by decide +kernel

def run7_35Hard : List Nat := []

def run7_35Cuts : Marks := [([], []),
  ([], []),
  ([], [(4756227, 1083298795, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(6135058, 1082617685, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7636400, 1084818397, 3)]),
  ([], [(7962862, 1085246029, 3)]),
  ([], [(8295530, 1083677422, 1)])]

theorem run7_35Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 11 33 11 7 7 198655 0 7 2 128 30719 40959 [(2, 11)] [(11, 5)]
  run7_35Hard run7_35Cuts 16 32 = true := by decide +kernel

theorem run7_35Table : hardAll true 71 0 run7_35Hard = true := by decide +kernel

theorem run7_35Codes : codes true 71 0 run7_35Cuts = true := by decide +kernel

def run7_36Hard : List Nat := []

def run7_36Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([(3, .cols .cell .cell)], [(5224181, 1077210211, 1)]),
  ([(4, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7319703, 1079400912, 1)]),
  ([], []),
  ([(3, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([], [])]

theorem run7_36Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 11 33 11 7 7 198655 0 7 2 128 40959 49151 [(2, 8), (2, 9), (2, 10), (2,
  11)] [(11, 4)] run7_36Hard run7_36Cuts 16 32 = true := by decide +kernel

theorem run7_36Table : hardAll true 71 0 run7_36Hard = true := by decide +kernel

theorem run7_36Codes : codes true 71 0 run7_36Cuts = true := by decide +kernel

end AsIf.Digamma
