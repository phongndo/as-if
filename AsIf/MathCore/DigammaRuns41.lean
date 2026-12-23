import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run12. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run12_13Hard : List Nat := [2157134, 2492739]

def run12_13Cuts : Marks := [([], [(2111929, 1095190858, 6)]),
  ([(13, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([], [(2570677, 1095287660, 6)]),
  ([], []),
  ([], []),
  ([(11, .cols .cell .cell)], []),
  ([], []),
  ([(11, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run12_13Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 6 33 10 6 7 129087 0 12 6 4096 239 703 [(6, 2), (6, 3), (6, 4), (6,
  5), (6, 6)] [(4, 3), (5, 9), (6, 2)] run12_13Hard run12_13Cuts 16 32 = true := by decide +kernel

theorem run12_13Table : hardAll true 76 0 run12_13Hard = true := by decide +kernel

theorem run12_13Codes : codes true 76 0 run12_13Cuts = true := by decide +kernel

def run12_14Hard : List Nat := []

def run12_14Cuts : Marks := [([], [(2102481, 1089466953, 1)]),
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
  ([], [(3833121, 1088846407, 0)]),
  ([(2, .cols .cell .cell)], [(4033841, 1088680025, 0)]),
  ([], [])]

theorem run12_14Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 6 33 10 6 7 129087 0 12 6 4096 703 1343 [(6, 5), (6, 6)] [(6, 10)]
  run12_14Hard run12_14Cuts 16 32 = true := by decide +kernel

theorem run12_14Table : hardAll true 76 0 run12_14Hard = true := by decide +kernel

theorem run12_14Codes : codes true 76 0 run12_14Cuts = true := by decide +kernel

def run12_15Hard : List Nat := [2236124, 2762085]

def run12_15Cuts : Marks := [([], []),
  ([(3, .cols .cell .cell), (6, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([(3, .cols .cell .cell)], []),
  ([(6, .cols .cell (.cols .cell (.cols (.cols .cell (.cols (.rows .cell .cell) .cell)) .cell)))], [(2877141, 1074792217, 2)]),
  ([], []),
  ([], []),
  ([(4, .cols .cell .cell)], [(3229419, 1071229042, 1)]),
  ([], []),
  ([], [(3411333, 1087425519, 11), (3497418, 1086338197, 10)]),
  ([(5, .cols (.cols .cell .cell) .cell)], []),
  ([], [(3720843, 1081321036, 4)]),
  ([], []),
  ([], [(3956148, 1086788871, 11)]),
  ([], [])]

theorem run12_15Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 6 33 10 6 7 129087 0 12 6 4096 1343 1791 [(5, 0), (6, 0), (6, 1), (6,
  2), (6, 3), (6, 4), (6, 5), (6, 6)] [(6, 2), (5, 9), (4, 2)] run12_15Hard run12_15Cuts 16 32 = true := by decide +kernel

theorem run12_15Table : hardAll true 76 0 run12_15Hard = true := by decide +kernel

theorem run12_15Codes : codes true 76 0 run12_15Cuts = true := by decide +kernel

def run12_16Hard : List Nat := []

def run12_16Cuts : Marks := [([], []),
  ([], []),
  ([], [(2481933, 1057687265, 0)]),
  ([(1, .cols .cell .cell)], []),
  ([], []),
  ([], [(2772739, 1063996493, 0)]),
  ([], []),
  ([], []),
  ([(1, .cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell)], []),
  ([], [(3294986, 1060704827, 0)]),
  ([], []),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run12_16Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 4 33 10 6 7 129087 0 12 6 4096 1791 1807 [(6, 0), (6, 1), (6, 2), (6,
  3), (6, 4)] [(4, 1)] run12_16Hard run12_16Cuts 16 32 = true := by decide +kernel

theorem run12_16Table : hardAll true 76 0 run12_16Hard = true := by decide +kernel

theorem run12_16Codes : codes true 76 0 run12_16Cuts = true := by decide +kernel

def run12_17Hard : List Nat := [2176793, 2717469]

def run12_17Cuts : Marks := [([(1, .cols .cell (.cols (.cols .cell (.cols .cell (.rows .cell .cell))) (.cols (.cols .cell (.rows .cell .cell)) .cell)))], [(2189083, 3166235085,
  0)]),
  ([(1, .cols (.cols .cell (.cols (.cols .cell (.rows .cell .cell)) .cell)) (.cols (.cols .cell (.cols .cell (.rows .cell .cell))) (.cols (.cols (.rows
  .cell .cell) .cell) .cell)))], []),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols (.rows (.rows .cell (.rows .cell (.rows (.rows
  (.rows .cell .cell) .cell) .cell))) (.rows (.rows (.rows (.rows (.rows .cell .gone) .gone) (.rows (.rows .cell .cell) .cell)) (.rows .cell .cell))
  (.rows (.rows .cell (.rows .cell (.rows .cell .cell))) .cell))) .cell) .cell)))], [(2422555, 3124928953, 0), (2424603, 3121675121, 0), (2428699,
  3107379303, 0), (2430747, 930758053, 0), (2432795, 961943165, 0), (2436891, 974698428, 0)]),
  ([(1, .cols .cell (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols (.rows (.rows .cell (.rows (.rows .cell .cell) .cell)) .cell) .cell) (.cols
  .cell .cell))))], []),
  ([(1, .cols .cell (.cols .cell (.cols (.cols (.rows .cell .cell) .cell) .cell)))], []),
  ([(1, .cols .cell (.cols (.cols .cell .cell) (.cols (.cols .cell (.rows (.rows .cell .cell) (.rows .cell (.rows (.rows .cell (.rows .cell .cell))
  (.rows (.rows (.rows .cell .cell) .cell) (.rows (.rows .cell .gone) .gone)))))) (.cols .cell .cell))))], [(2756378, 1032831698, 0), (2762524,
  3157168589, 0), (2811676, 3150776549, 0), (2873116, 3125695467, 0), (2877212, 3118335191, 0), (2879260, 3112006654, 0), (2881308, 3095108776, 0),
  (2883356, 956250521, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols .cell (.cols (.cols .cell (.rows (.rows (.rows (.rows (.rows (.rows .cell .cell)
  (.rows .cell .cell)) (.rows .cell .cell)) (.rows .cell .cell)) (.rows (.rows .cell (.rows (.rows .cell .cell) .cell)) .cell)) (.rows (.rows .cell
  .cell) .cell))) (.cols .cell .cell))))], [(2885404, 966724596, 0), (2891548, 979260678, 0), (2916124, 994456215, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols .cell (.cols (.cols .cell (.rows (.rows .cell .cell) .cell)) (.cols .cell
  .cell))))], []),
  ([(1, .cols .cell (.cols .cell (.cols (.cols .cell (.rows .cell (.rows .cell (.rows (.rows (.rows .cell .cell) .cell) .cell)))) (.cols (.rows (.rows
  (.rows .cell (.rows .cell (.rows .cell .cell))) .cell) (.rows .cell (.rows .cell (.rows .cell (.rows .cell .cell))))) .cell))))], [(3243806,
  3176245660, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols (.cols .cell (.rows (.rows .cell .cell) .cell)) (.cols (.rows (.rows .cell .cell) (.rows (.rows (.rows .cell
  (.rows (.rows .cell .gone) .gone)) (.rows (.rows (.rows .cell .cell) .cell) (.rows (.rows .cell .cell) .cell))) (.rows (.rows .cell .cell) .cell)))
  .cell))))], [(3313437, 3144641051, 0), (3354397, 3106346730, 0), (3356445, 930875481, 0), (3358493, 960925644, 0), (3366685, 979918550, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols (.rows (.rows (.rows (.rows .cell .cell) .cell) (.rows (.rows (.rows .cell (.rows .cell .cell))
  .cell) .cell)) .cell) .cell))))], [(3495708, 1029253476, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols (.rows .cell .cell) .cell))))], [(3587867, 1037048499, 0), (3614485, 1051664973, 0)]),
  ([(1, .cols .cell (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell (.rows .cell .cell)))))], [(3782430, 3150068293, 0)])]

theorem run12_17Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 3 33 10 6 7 129087 0 12 6 4096 1807 1823 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (5, 0), (6, 0), (6, 1), (6, 2), (6, 3)] [(4, 1)] run12_17Hard run12_17Cuts 16 29 = true := by decide +kernel

theorem run12_17Table : hardAll true 76 0 run12_17Hard = true := by decide +kernel

theorem run12_17Codes : codes true 76 0 run12_17Cuts = true := by decide +kernel

def run12_18Hard : List Nat := []

def run12_18Cuts : Marks := [([(1, .cols .cell (.cols .cell (.cols .cell (.cols .cell (.rows (.rows (.rows (.rows (.rows .cell (.rows .cell .cell)) (.rows .cell .cell)) (.rows
  .cell .cell)) (.rows (.rows .cell (.rows (.rows .cell .cell) (.rows .cell .cell))) (.rows (.rows .gone (.rows .gone .cell)) (.rows (.rows .cell
  .cell) .cell)))) (.rows (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell) (.rows (.rows .cell .cell) .cell)) (.rows (.rows .cell .cell)
  .cell)))))))], [(3852062, 3110721905, 0), (3854110, 3093938916, 0), (3856158, 954851577, 0)]),
  ([(1, .cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols (.cols .cell .cell) (.cols .cell (.rows (.rows .cell (.rows .cell .cell))
  .cell)))))], [(4022046, 1012811937, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols .cell (.rows .cell .cell)))))], [(4130582, 1051772442, 0)])]

theorem run12_18Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 3 33 10 6 7 129087 0 12 6 4096 1807 1823 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (5, 0), (6, 0), (6, 1), (6, 2), (6, 3)] [(4, 1)] run12_18Hard run12_18Cuts 29 32 = true := by decide +kernel

theorem run12_18Table : hardAll true 76 0 run12_18Hard = true := by decide +kernel

theorem run12_18Codes : codes true 76 0 run12_18Cuts = true := by decide +kernel

def run12_19Hard : List Nat := [2801505, 3372896]

def run12_19Cuts : Marks := [([(5, .cols .cell .cell), (6, .cols .cell .cell), (7, .cols (.cols (.cols .cell .cell) .cell) .cell), (8, .cols (.cols .cell .cell) .cell)], []),
  ([(6, .cols (.cols .cell .cell) .cell), (7, .cols .cell .cell), (8, .cols (.cols .cell .cell) .cell)], []),
  ([(4, .cols (.cols (.cols .cell .cell) .cell) .cell), (7, .cols .cell .cell), (8, .cols (.cols .cell .cell) (.cols (.cols (.cols .cell .cell) .cell)
  .cell))], [(2420512, 3193293874, 7)]),
  ([(7, .cols .cell .cell), (8, .cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell))], [(2520866, 3197240888, 7), (2613027, 3198414480, 7)]),
  ([(6, .cols .cell .cell), (7, .cols .cell .cell), (8, .cols (.cols (.cols .cell .cell) (.cols .cell .cell)) .cell)], []),
  ([(7, .cols .cell .cell), (8, .cols (.cols (.cols .cell .cell) .cell) .cell)], []),
  ([(7, .cols .cell (.cols .cell .cell)), (8, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(2912046, 3209428423, 7), (2944804, 3198886183, 7)]),
  ([(6, .cols (.cols .cell (.cols .cell .cell)) .cell), (7, .cols .cell .cell), (8, .cols (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell))
  (.cols .cell (.cols .cell .cell)))], []),
  ([(6, .cols .cell .cell), (7, .cols .cell .cell), (8, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols .cell .cell))], []),
  ([(7, .cols .cell .cell), (8, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell)], []),
  ([(5, .cols .cell .cell), (6, .cols .cell .cell), (7, .cols .cell (.cols .cell .cell)), (8, .cols (.cols (.cols (.cols .cell .cell) .cell) (.cols
  .cell .cell)) (.cols .cell .cell))], []),
  ([(6, .cols .cell (.cols .cell .cell)), (7, .cols .cell .cell), (8, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols .cell .cell))],
  [(3587871, 3179478582, 7), (3616546, 3192000085, 7)]),
  ([(7, .cols (.cols .cell .cell) .cell), (8, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols .cell .cell))], []),
  ([(7, .cols .cell .cell), (8, .cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)) (.cols .cell .cell))], [(3866416, 3209696599, 6),
  (3897122, 3190449843, 7)]),
  ([(7, .cols .cell (.cols (.cols .cell .cell) .cell)), (8, .cols (.cols (.cols (.cols (.rows .cell (.rows .cell .cell)) .cell) .cell) .cell) .cell)],
  [(3936081, 3224236149, 4), (4013855, 3169693341, 7)]),
  ([(7, .cols .cell .cell), (8, .cols (.cols (.cols (.cols (.rows .cell (.rows .cell (.rows .cell .cell))) .cell) .cell) (.cols .cell .cell)) (.cols
  .cell .cell))], [])]

theorem run12_19Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 4 33 10 6 7 129087 0 12 6 4096 1823 1927 [(3, 0), (4, 0), (5, 0), (6,
  0), (6, 1), (6, 2), (6, 3), (6, 4)] [(4, 5), (3, 3)] run12_19Hard run12_19Cuts 16 32 = true := by decide +kernel

theorem run12_19Table : hardAll true 76 0 run12_19Hard = true := by decide +kernel

theorem run12_19Codes : codes true 76 0 run12_19Cuts = true := by decide +kernel

def run12_20Hard : List Nat := []

def run12_20Cuts : Marks := [([], []),
  ([(21, .cols .cell .cell)], []),
  ([], []),
  ([], [(2514921, 3265321561, 2)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3477467, 3258614347, 9)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(4022174, 3242229242, 22)]),
  ([(6, .cols .cell .cell)], [])]

theorem run12_20Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 3 33 10 6 7 129087 0 12 6 4096 1927 2031 [(6, 0), (6, 1), (6, 2), (6,
  3)] [(3, 6), (2, 9), (1, 10)] run12_20Hard run12_20Cuts 16 32 = true := by decide +kernel

theorem run12_20Table : hardAll true 76 0 run12_20Hard = true := by decide +kernel

theorem run12_20Codes : codes true 76 0 run12_20Cuts = true := by decide +kernel

def run12_21Hard : List Nat := []

def run12_21Cuts : Marks := [([], []),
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

theorem run12_21Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 0 33 10 6 7 129087 0 12 6 4096 2031 2048 [(6, 0)] [(0, 17)]
  run12_21Hard run12_21Cuts 16 32 = true := by decide +kernel

theorem run12_21Table : hardAll true 76 0 run12_21Hard = true := by decide +kernel

theorem run12_21Codes : codes true 76 0 run12_21Cuts = true := by decide +kernel

def run12_22Hard : List Nat := []

def run12_22Cuts : Marks := [([], []),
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
  ([], [(6195222, 1120655958, 8)])]

theorem run12_22Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 2 33 10 6 7 129087 0 12 6 4096 1 43 [(6, 0), (6, 1), (6, 2)] [(0, 16),
  (1, 9), (2, 2)] run12_22Hard run12_22Cuts 32 48 = true := by decide +kernel

theorem run12_22Table : hardAll true 76 0 run12_22Hard = true := by decide +kernel

theorem run12_22Codes : codes true 76 0 run12_22Cuts = true := by decide +kernel

def run12_23Hard : List Nat := [5961775]

def run12_23Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(5079092, 1111514759, 19)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(5560386, 1109328025, 16)]),
  ([], []),
  ([], []),
  ([], [(5922920, 1105396755, 10)]),
  ([], []),
  ([], [])]

theorem run12_23Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 4 33 10 6 7 129087 0 12 6 4096 43 239 [(6, 2), (6, 3), (6, 4)] [(2,
  7), (3, 9), (4, 6)] run12_23Hard run12_23Cuts 32 48 = true := by decide +kernel

theorem run12_23Table : hardAll true 76 0 run12_23Hard = true := by decide +kernel

theorem run12_23Codes : codes true 76 0 run12_23Cuts = true := by decide +kernel

def run12_24Hard : List Nat := []

def run12_24Cuts : Marks := [([], []),
  ([], []),
  ([], [(4555385, 1093559803, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(5878120, 1096755316, 8)]),
  ([], []),
  ([], [(6093084, 1098501875, 11)]),
  ([], [])]

theorem run12_24Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 6 33 10 6 7 129087 0 12 6 4096 239 703 [(6, 4), (6, 5), (6, 6)] [(4,
  3), (5, 9), (6, 2)] run12_24Hard run12_24Cuts 32 48 = true := by decide +kernel

theorem run12_24Table : hardAll true 76 0 run12_24Hard = true := by decide +kernel

theorem run12_24Codes : codes true 76 0 run12_24Cuts = true := by decide +kernel

def run12_25Hard : List Nat := []

def run12_25Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(5055699, 1089964598, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(2, .cols .cell .cell)], []),
  ([], [(6052994, 1090756173, 2)]),
  ([], [])]

theorem run12_25Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 6 33 10 6 7 129087 0 12 6 4096 703 1343 [(6, 5), (6, 6)] [(6, 10)]
  run12_25Hard run12_25Cuts 32 48 = true := by decide +kernel

theorem run12_25Table : hardAll true 76 0 run12_25Hard = true := by decide +kernel

theorem run12_25Codes : codes true 76 0 run12_25Cuts = true := by decide +kernel

def run12_26Hard : List Nat := []

def run12_26Cuts : Marks := [([], []),
  ([], []),
  ([], [(4463960, 1088240569, 12)]),
  ([], []),
  ([], []),
  ([(4, .cols .cell .cell)], []),
  ([(2, .cols .cell (.cols .cell .cell))], [(5029626, 1068677314, 0)]),
  ([], []),
  ([], [(5332723, 1070668553, 0)]),
  ([], []),
  ([], []),
  ([], [(5729962, 1079655312, 3)]),
  ([(2, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run12_26Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 6 33 10 6 7 129087 0 12 6 4096 1343 1791 [(6, 2), (6, 3), (6, 4), (6,
  5), (6, 6)] [(6, 2), (5, 9), (4, 2)] run12_26Hard run12_26Cuts 32 48 = true := by decide +kernel

theorem run12_26Table : hardAll true 76 0 run12_26Hard = true := by decide +kernel

theorem run12_26Codes : codes true 76 0 run12_26Cuts = true := by decide +kernel

end AsIf.Digamma
