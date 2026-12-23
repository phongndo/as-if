import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run9. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run9_20Hard : List Nat := []

def run9_20Cuts : Marks := [([(1, .cols .cell .cell)], []),
  ([(1, .cols (.cols .cell .cell) .cell)], [(456474, 3202324042, 0)]),
  ([(1, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(538465, 3207361668, 0)]),
  ([(1, .cols .cell .cell)], [(964459, 3207182112, 0)]),
  ([(1, .cols (.cols .cell .cell) .cell)], [(1079079, 3201519757, 0)]),
  ([(1, .cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) (.cols (.cols .cell (.cols .cell .cell)) .cell))], []),
  ([(1, .cols (.cols .cell .cell) (.cols (.cols (.cols .cell (.cols (.rows .cell .cell) .cell)) .cell) .cell))], []),
  ([(1, .cols (.cols .cell .cell) .cell)], [(2062086, 3192922816, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell)], []),
  ([(1, .cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) .cell)], []),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)))], []),
  ([(1, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(2963200, 3184421770, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell
  .cell) .cell))], [(3307283, 3188278296, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols (.rows .cell (.cols .cell (.rows .cell .cell))) .cell) .cell) .cell) .cell) (.cols .cell (.cols .cell (.cols
  .cell .cell))))], [(3422063, 3202578209, 0), (3618613, 3194260582, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols .cell (.rows .cell (.cols .cell (.rows .cell .cell))))) .cell)
  (.cols .cell .cell)) (.cols .cell .cell))], []),
  ([(1, .cols (.cols (.cols (.cols (.cols (.rows (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) (.rows (.cols .cell .cell) .cell)) (.cols (.rows
  (.cols (.rows (.rows .cell .cell) (.rows .cell .gone)) .cell) (.cols (.rows (.rows .cell .cell) .cell) (.rows .cell (.rows .cell .cell)))) (.rows
  (.cols .cell .cell) (.cols .cell (.rows .cell .cell))))) (.rows .cell (.cols .cell .cell))) (.cols .cell .cell)) (.cols (.cols .cell (.rows .cell
  (.cols .cell .cell))) .cell)) (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell))) (.cols .cell .cell))], [(4044544, 3156319779, 0),
  (4110079, 3131872555, 0), (4126463, 3070077649, 0), (4142862, 3175494977, 0)])]

theorem run9_20Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 6 33 10 7 8 246271 0 9 4 512 14079 14207 [(0, 0), (1, 0), (2, 0), (2,
  1), (3, 1), (3, 2), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6)] [(7, 1)] run9_20Hard run9_20Cuts 0 16 = true := by decide +kernel

theorem run9_20Table : hardAll true 73 0 run9_20Hard = true := by decide +kernel

theorem run9_20Codes : codes true 73 0 run9_20Cuts = true := by decide +kernel

def run9_21Hard : List Nat := []

def run9_21Cuts : Marks := [([(2, .cols .cell .cell)], []),
  ([(5, .cols .cell .cell), (7, .cols .cell .cell), (8, .cols .cell (.cols (.cols .cell .cell) .cell))], []),
  ([(2, .cols .cell .cell), (8, .cols .cell .cell)], [(620915, 3225923528, 4), (702351, 3209868481, 7)]),
  ([(3, .cols (.cols .cell (.cols .cell .cell)) .cell), (6, .cols (.cols .cell .cell) .cell), (8, .cols (.cols .cell .cell) .cell)], [(1030526,
  3226017230, 4), (1046406, 3208686855, 7), (1046822, 3223864786, 4)]),
  ([(3, .cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell), (5, .cols .cell .cell), (8, .cols .cell .cell)], []),
  ([(5, .cols .cell .cell), (8, .cols .cell (.cols (.cols (.cols .cell (.cols .cell (.rows .cell .cell))) .cell) .cell))], []),
  ([(8, .cols (.cols .cell .cell) .cell)], []),
  ([], [(1898630, 3218953089, 5)]),
  ([(8, .cols (.cols .cell .cell) .cell)], [(2307983, 3207142024, 7)]),
  ([(8, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(2603121, 3217582203, 6)]),
  ([(7, .cols .cell .cell), (8, .cols .cell .cell)], [(2733993, 3208126973, 7)]),
  ([(2, .cols .cell .cell), (7, .cols .cell .cell), (8, .cols (.cols .cell .cell) .cell)], [(3029010, 3213774830, 6)]),
  ([(5, .cols (.cols .cell .cell) .cell), (7, .cols (.cols .cell .cell) (.cols .cell .cell)), (8, .cols .cell .cell)], []),
  ([(8, .cols .cell .cell)], []),
  ([(6, .cols .cell .cell), (8, .cols .cell .cell)], []),
  ([(7, .cols .cell (.cols .cell .cell)), (8, .cols .cell .cell)], [])]

theorem run9_21Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 7 33 10 7 8 246271 0 9 4 512 14207 15167 [(3, 2), (4, 2), (4, 3), (4,
  4), (4, 5), (4, 6), (4, 7)] [(7, 7), (6, 1)] run9_21Hard run9_21Cuts 0 16 = true := by decide +kernel

theorem run9_21Table : hardAll true 73 0 run9_21Hard = true := by decide +kernel

theorem run9_21Codes : codes true 73 0 run9_21Cuts = true := by decide +kernel

def run9_22Hard : List Nat := []

def run9_22Cuts : Marks := [([], []),
  ([], []),
  ([(17, .cols (.cols .cell (.cols .cell .cell)) .cell)], [(736386, 3242011804, 12)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3374536, 3249617664, 6)]),
  ([], [(3472227, 3236009659, 17)]),
  ([], []),
  ([], [])]

theorem run9_22Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 6 33 10 7 8 246271 0 9 4 512 15167 16031 [(4, 3), (4, 4), (4, 5), (4,
  6)] [(6, 9), (5, 9)] run9_22Hard run9_22Cuts 0 16 = true := by decide +kernel

theorem run9_22Table : hardAll true 73 0 run9_22Hard = true := by decide +kernel

theorem run9_22Codes : codes true 73 0 run9_22Cuts = true := by decide +kernel

def run9_23Hard : List Nat := []

def run9_23Cuts : Marks := [([], []),
  ([], [(327525, 3267807745, 12)]),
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
  ([(18, .cols .cell .cell)], []),
  ([], [])]

theorem run9_23Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 5 33 10 7 8 246271 0 9 4 512 16031 16315 [(4, 2), (4, 3), (4, 4), (4,
  5)] [(5, 1), (4, 10), (3, 10), (2, 3)] run9_23Hard run9_23Cuts 0 16 = true := by decide +kernel

theorem run9_23Table : hardAll true 73 0 run9_23Hard = true := by decide +kernel

theorem run9_23Codes : codes true 73 0 run9_23Cuts = true := by decide +kernel

def run9_24Hard : List Nat := []

def run9_24Cuts : Marks := [([], []),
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

theorem run9_24Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 2 33 10 7 8 246271 0 9 4 512 16315 16373 [(4, 0), (4, 1), (4, 2)] [(2,
  7), (1, 11), (0, 8)] run9_24Hard run9_24Cuts 0 16 = true := by decide +kernel

theorem run9_24Table : hardAll true 73 0 run9_24Hard = true := by decide +kernel

theorem run9_24Codes : codes true 73 0 run9_24Cuts = true := by decide +kernel

def run9_25Hard : List Nat := []

def run9_25Cuts : Marks := [([], []),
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

theorem run9_25Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 0 33 10 7 8 246271 0 9 4 512 16373 16384 [(4, 0)] [(0, 11)] run9_25Hard
  run9_25Cuts 0 16 = true := by decide +kernel

theorem run9_25Table : hardAll true 73 0 run9_25Hard = true := by decide +kernel

theorem run9_25Codes : codes true 73 0 run9_25Cuts = true := by decide +kernel

def run9_26Hard : List Nat := []

def run9_26Cuts : Marks := [([], []),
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

theorem run9_26Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 1 33 10 7 8 246271 0 9 4 512 1 35 [(4, 0), (4, 1)] [(0, 18), (1, 8)]
  run9_26Hard run9_26Cuts 16 32 = true := by decide +kernel

theorem run9_26Table : hardAll true 73 0 run9_26Hard = true := by decide +kernel

theorem run9_26Codes : codes true 73 0 run9_26Cuts = true := by decide +kernel

def run9_27Hard : List Nat := []

def run9_27Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(6291650, 1119251748, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run9_27Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 4 33 10 7 8 246271 0 9 4 512 35 207 [(4, 1), (4, 2), (4, 3), (4, 4)]
  [(1, 2), (2, 10), (3, 10), (4, 3)] run9_27Hard run9_27Cuts 16 32 = true := by decide +kernel

theorem run9_27Table : hardAll true 73 0 run9_27Hard = true := by decide +kernel

theorem run9_27Codes : codes true 73 0 run9_27Cuts = true := by decide +kernel

def run9_28Hard : List Nat := []

def run9_28Cuts : Marks := [([], []),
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
  ([(2, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell)], []),
  ([], [(7963007, 1111911934, 10)]),
  ([], [])]

theorem run9_28Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 6 33 10 7 8 246271 0 9 4 512 207 831 [(4, 4), (4, 5), (4, 6)] [(4, 7),
  (5, 10), (6, 3)] run9_28Hard run9_28Cuts 16 32 = true := by decide +kernel

theorem run9_28Table : hardAll true 73 0 run9_28Hard = true := by decide +kernel

theorem run9_28Codes : codes true 73 0 run9_28Cuts = true := by decide +kernel

def run9_29Hard : List Nat := []

def run9_29Cuts : Marks := [([], []),
  ([], []),
  ([], [(4801729, 1100957041, 7)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(6293480, 1097316898, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run9_29Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 7 33 10 7 8 246271 0 9 4 512 831 2175 [(4, 6), (4, 7)] [(6, 7), (7, 7)]
  run9_29Hard run9_29Cuts 16 32 = true := by decide +kernel

theorem run9_29Table : hardAll true 73 0 run9_29Hard = true := by decide +kernel

theorem run9_29Codes : codes true 73 0 run9_29Cuts = true := by decide +kernel

def run9_30Hard : List Nat := []

def run9_30Cuts : Marks := [([], []),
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

theorem run9_30Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 8 33 10 7 8 246271 0 9 4 512 2175 4095 [(4, 7), (4, 8)] [(7, 3), (8,
  6)] run9_30Hard run9_30Cuts 16 32 = true := by decide +kernel

theorem run9_30Table : hardAll true 73 0 run9_30Hard = true := by decide +kernel

theorem run9_30Codes : codes true 73 0 run9_30Cuts = true := by decide +kernel

def run9_31Hard : List Nat := []

def run9_31Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(6181232, 1092110545, 4)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run9_31Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 9 33 10 7 8 246271 0 9 4 512 4095 6143 [(4, 8), (4, 9)] [(8, 4), (9,
  2)] run9_31Hard run9_31Cuts 16 32 = true := by decide +kernel

theorem run9_31Table : hardAll true 73 0 run9_31Hard = true := by decide +kernel

theorem run9_31Codes : codes true 73 0 run9_31Cuts = true := by decide +kernel

def run9_32Hard : List Nat := []

def run9_32Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(3, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(3, .cols .cell .cell)], [])]

theorem run9_32Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 9 33 10 7 8 246271 0 9 4 512 6143 8191 [(4, 8), (4, 9)] [(9, 4)]
  run9_32Hard run9_32Cuts 16 32 = true := by decide +kernel

theorem run9_32Table : hardAll true 73 0 run9_32Hard = true := by decide +kernel

theorem run9_32Codes : codes true 73 0 run9_32Cuts = true := by decide +kernel

def run9_33Hard : List Nat := []

def run9_33Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(4, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7266705, 1087626537, 3)]),
  ([], []),
  ([], []),
  ([], [(8087342, 1085818088, 0)]),
  ([], [(8169283, 1085798325, 0), (8316187, 1086583525, 1)])]

theorem run9_33Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 9 33 10 7 8 246271 0 9 4 512 8191 10239 [(4, 8), (4, 9)] [(9, 4)]
  run9_33Hard run9_33Cuts 16 32 = true := by decide +kernel

theorem run9_33Table : hardAll true 73 0 run9_33Hard = true := by decide +kernel

theorem run9_33Codes : codes true 73 0 run9_33Cuts = true := by decide +kernel

end AsIf.Digamma
