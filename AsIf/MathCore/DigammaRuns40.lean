import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run12. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run12_0Hard : List Nat := []

def run12_0Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(11, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([(1, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run12_0Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 2 33 10 6 7 129087 0 12 6 4096 1 43 [(6, 0), (6, 1), (6, 2)] [(0, 16),
  (1, 9), (2, 2)] run12_0Hard run12_0Cuts 0 16 = true := by decide +kernel

theorem run12_0Table : hardAll true 76 0 run12_0Hard = true := by decide +kernel

theorem run12_0Codes : codes true 76 0 run12_0Cuts = true := by decide +kernel

def run12_1Hard : List Nat := []

def run12_1Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1218711, 1101934363, 5)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(2054267, 1103620609, 8)])]

theorem run12_1Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 4 33 10 6 7 129087 0 12 6 4096 43 239 [(6, 2), (6, 3), (6, 4)] [(2, 7),
  (3, 9), (4, 6)] run12_1Hard run12_1Cuts 0 16 = true := by decide +kernel

theorem run12_1Table : hardAll true 76 0 run12_1Hard = true := by decide +kernel

theorem run12_1Codes : codes true 76 0 run12_1Cuts = true := by decide +kernel

def run12_2Hard : List Nat := []

def run12_2Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(559734, 1093195062, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1706465, 1094669918, 4)]),
  ([], []),
  ([], [(1970462, 1098094228, 11)])]

theorem run12_2Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 6 33 10 6 7 129087 0 12 6 4096 239 703 [(6, 4), (6, 5), (6, 6)] [(4,
  3), (5, 9), (6, 2)] run12_2Hard run12_2Cuts 0 16 = true := by decide +kernel

theorem run12_2Table : hardAll true 76 0 run12_2Hard = true := by decide +kernel

theorem run12_2Codes : codes true 76 0 run12_2Cuts = true := by decide +kernel

def run12_3Hard : List Nat := []

def run12_3Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(791569, 1090860987, 4)]),
  ([], []),
  ([], [(1080009, 1092682085, 9)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1733917, 1088500629, 0)]),
  ([], []),
  ([], [])]

theorem run12_3Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 6 33 10 6 7 129087 0 12 6 4096 703 1343 [(6, 6)] [(6, 10)] run12_3Hard
  run12_3Cuts 0 16 = true := by decide +kernel

theorem run12_3Table : hardAll true 76 0 run12_3Hard = true := by decide +kernel

theorem run12_3Codes : codes true 76 0 run12_3Cuts = true := by decide +kernel

def run12_4Hard : List Nat := [1683123]

def run12_4Cuts : Marks := [([(1, .cols .cell .cell)], []),
  ([], [(157169, 1084932652, 9), (228974, 1081765695, 5)]),
  ([(6, .cols (.cols .cell .cell) .cell)], [(347554, 1086353136, 11)]),
  ([], []),
  ([(3, .cols .cell .cell)], []),
  ([(3, .cols .cell (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell))], []),
  ([(1, .cols .cell .cell), (3, .cols .cell (.cols .cell (.cols .cell .cell)))], []),
  ([(1, .cols .cell (.cols .cell .cell)), (3, .cols .cell .cell)], []),
  ([], [(1175221, 1077108830, 3)]),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1957368, 1085196827, 9)]),
  ([], [(2086643, 1068404358, 0)])]

theorem run12_4Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 6 33 10 6 7 129087 0 12 6 4096 1343 1791 [(6, 0), (6, 1), (6, 2), (6,
  3), (6, 4), (6, 5), (6, 6)] [(6, 2), (5, 9), (4, 2)] run12_4Hard run12_4Cuts 0 16 = true := by decide +kernel

theorem run12_4Table : hardAll true 76 0 run12_4Hard = true := by decide +kernel

theorem run12_4Codes : codes true 76 0 run12_4Cuts = true := by decide +kernel

def run12_5Hard : List Nat := []

def run12_5Cuts : Marks := [([(1, .cols .cell (.cols .cell (.cols .cell (.cols .cell (.rows .cell (.rows .cell .cell))))))], []),
  ([(1, .cols .cell .cell)], []),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([(1, .cols .cell .cell)], []),
  ([], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], [(896773, 1059771841, 0)]),
  ([], []),
  ([(1, .cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell))], []),
  ([(1, .cols .cell .cell)], []),
  ([(1, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([], [])]

theorem run12_5Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 4 33 10 6 7 129087 0 12 6 4096 1791 1807 [(4, 0), (5, 0), (6, 0), (6,
  1), (6, 2), (6, 3), (6, 4)] [(4, 1)] run12_5Hard run12_5Cuts 0 16 = true := by decide +kernel

theorem run12_5Table : hardAll true 76 0 run12_5Hard = true := by decide +kernel

theorem run12_5Codes : codes true 76 0 run12_5Cuts = true := by decide +kernel

def run12_6Hard : List Nat := [136981]

def run12_6Cuts : Marks := [([(1, .cols (.cols (.cols .cell .cell) (.cols (.cols .cell (.rows .cell .cell)) (.cols (.rows .cell (.rows (.rows (.rows .cell (.rows .cell .cell))
  .cell) (.rows .cell (.rows (.rows .cell .cell) .cell)))) (.rows .cell .cell)))) (.cols (.cols .cell .cell) (.cols .cell .cell)))], [(77589,
  3152347647, 0), (130837, 3124538479, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell (.cols (.rows (.rows (.rows (.rows (.rows (.rows .cell .gone) .gone) (.rows (.rows .cell .cell) .cell)) (.rows
  .cell .cell)) (.rows (.rows (.rows .cell (.rows .cell .cell)) .cell) .cell)) (.rows (.rows .cell (.rows .cell .cell)) .cell)) .cell))) (.cols (.cols
  .cell .cell) (.cols .cell .cell)))], [(134933, 3111828782, 0), (139029, 964491621, 0), (143125, 977083524, 0), (147221, 983397787, 0), (206615,
  3180284856, 0), (210710, 3170373653, 0)]),
  ([(1, .cols (.cols (.cols .cell (.cols .cell (.rows (.rows .cell .cell) .cell))) (.cols .cell (.cols (.rows .cell .cell) .cell))) (.cols (.cols (.cols
  .cell .cell) .cell) .cell))], [(272152, 3184571733, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell (.cols (.rows .cell (.rows .cell .cell)) (.rows (.rows .cell (.rows (.rows .cell (.rows .cell .cell)) .cell))
  (.rows (.rows (.rows .cell (.rows (.rows .cell .cell) (.rows .cell .gone))) (.rows (.rows (.rows .gone .cell) .cell) (.rows .cell .cell))) (.rows
  (.rows (.rows .cell .cell) .cell) .cell)))))) (.cols (.cols (.cols .cell .cell) .cell) .cell))], [(474902, 3083812309, 0), (476950, 962089615, 0),
  (478998, 971325252, 0), (481046, 976168716, 0), (491286, 988728126, 0), (491288, 3181218377, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell (.cols .cell (.rows (.rows .cell (.rows (.rows .cell .cell) .cell)) .cell)))) (.cols (.cols (.cols (.rows (.rows
  (.rows .cell (.rows .cell (.rows .cell .cell))) .cell) .cell) (.rows .cell (.rows (.rows .cell (.rows .cell .cell)) .cell))) (.cols (.rows .cell
  .cell) .cell)) (.cols .cell .cell)))], [(528150, 1002663732, 0), (605974, 1013978062, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell (.cols .cell (.rows (.rows .cell .cell) .cell)))) (.cols (.cols (.cols (.rows .cell .cell) .cell) .cell) (.cols
  .cell .cell)))], [(741143, 3156082923, 0), (786199, 3147478495, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) (.cols (.cols (.cols (.rows (.rows (.rows (.rows (.rows .cell (.rows .cell .cell)) .cell) .cell) (.rows
  (.rows (.rows .cell .cell) (.rows .gone (.rows .cell .cell))) (.rows (.rows .cell .cell) .cell))) (.rows (.rows .cell (.rows (.rows .cell .cell)
  .cell)) (.rows .cell (.rows (.rows (.rows .cell .cell) .cell) .cell)))) (.rows .cell (.rows .cell (.rows .cell .cell)))) .cell) (.cols (.cols .cell
  .cell) (.cols (.rows .cell .cell) .cell))))], [(812823, 3136230678, 0), (829207, 3091055250, 0), (831255, 960068272, 0)]),
  ([(1, .cols (.cols (.cols .cell .cell) .cell) (.cols (.cols (.cols (.rows (.rows .cell .cell) .cell) (.rows (.rows .cell .cell) .cell)) .cell) (.cols
  .cell (.cols .cell .cell))))], [(962327, 1013589722, 0), (1017628, 3191416117, 0), (1023768, 3164153338, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols (.cols (.rows .cell .cell) (.rows (.rows .cell (.rows .cell .cell)) (.rows
  .cell (.rows .cell .cell)))) (.cols .cell .cell)) (.cols .cell .cell)))], [(1154839, 1024327604, 0), (1179416, 3138809240, 0)]),
  ([(1, .cols (.cols .cell .cell) (.cols (.cols (.cols .cell (.rows (.rows (.rows (.rows .cell (.rows .cell .cell)) (.rows (.rows (.rows .cell .gone)
  (.rows .gone .cell)) (.rows (.rows .cell .cell) (.rows .cell .cell)))) (.rows (.rows .cell .cell) (.rows .cell .cell))) (.rows (.rows .cell .cell)
  .cell))) (.cols .cell .cell)) (.cols .cell .cell)))], [(1199896, 3106213058, 0), (1201944, 946567054, 0)]),
  ([(1, .cols (.cols (.cols .cell .cell) .cell) (.cols (.cols (.cols .cell (.rows .cell .cell)) (.cols .cell .cell)) (.cols .cell .cell)))], [(1371931,
  3184713399, 0)])]

theorem run12_6Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 2 33 10 6 7 129087 0 12 6 4096 1807 1823 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (5, 0), (6, 0), (6, 1), (6, 2)] [(4, 1)] run12_6Hard run12_6Cuts 0 11 = true := by decide +kernel

theorem run12_6Table : hardAll true 76 0 run12_6Hard = true := by decide +kernel

theorem run12_6Codes : codes true 76 0 run12_6Cuts = true := by decide +kernel

def run12_7Hard : List Nat := []

def run12_7Cuts : Marks := [([(1, .cols .cell (.cols (.cols (.cols (.rows .cell .cell) .cell) (.cols (.rows .cell (.rows .cell (.rows .cell (.rows .cell (.rows .cell .cell)))))
  .cell)) (.cols .cell (.cols .cell .cell))))], [(1459991, 1032287179, 0), (1466137, 3159294176, 0), (1548057, 3146695883, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) (.cols (.cols (.cols .cell .cell) (.cols (.rows (.rows (.rows (.rows (.rows .cell .cell) (.rows .cell
  (.rows .cell .gone))) (.rows (.rows .gone (.rows .cell .cell)) (.rows .cell .cell))) (.rows (.rows (.rows .cell (.rows .cell .cell)) (.rows .cell
  .cell)) .cell)) (.rows (.rows (.rows .cell .cell) .cell) (.rows .cell .cell))) .cell)) (.cols (.cols .cell .cell) .cell)))], [(1586969, 3119212600,
  0), (1589017, 3112146322, 0), (1591065, 3089209356, 0), (1593113, 959364670, 0)]),
  ([(1, .cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols (.cols (.cols .cell .cell) (.cols (.rows (.rows .cell (.rows .cell (.rows .cell
  .cell))) (.rows (.rows .cell .cell) .cell)) (.rows .cell .cell))) (.cols (.cols .cell .cell) (.cols .cell .cell))))], [(1804050, 1050031500, 0)]),
  ([(1, .cols .cell (.cols (.cols (.cols .cell (.rows .cell .cell)) (.cols .cell (.rows (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell) .cell)
  (.rows .cell (.rows .cell .cell))))) (.cols (.cols .cell .cell) .cell)))], [(1926937, 1023895987, 0)]),
  ([(1, .cols .cell (.cols (.cols .cell (.cols .cell (.rows (.rows (.rows .cell (.rows .cell (.rows .cell (.rows .cell .gone)))) (.rows (.rows (.rows
  .gone (.rows .cell .cell)) (.rows .cell .cell)) (.rows .cell .cell))) (.rows (.rows .cell (.rows .cell .cell)) (.rows .cell .cell))))) (.cols (.cols
  (.rows .cell .cell) .cell) .cell)))], [(1998618, 3109855868, 0), (2000666, 3076451422, 0), (2002714, 960543362, 0), (2008858, 978001396, 0)])]

theorem run12_7Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 3 33 10 6 7 129087 0 12 6 4096 1807 1823 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (5, 0), (6, 0), (6, 1), (6, 2), (6, 3)] [(4, 1)] run12_7Hard run12_7Cuts 11 16 = true := by decide +kernel

theorem run12_7Table : hardAll true 76 0 run12_7Hard = true := by decide +kernel

theorem run12_7Codes : codes true 76 0 run12_7Cuts = true := by decide +kernel

def run12_8Hard : List Nat := [1402729, 1554276]

def run12_8Cuts : Marks := [([(10, .cols (.cols .cell .cell) .cell)], []),
  ([(7, .cols .cell .cell), (9, .cols (.cols (.cols .cell .cell) .cell) .cell), (10, .cols .cell .cell)], []),
  ([(6, .cols (.cols (.cols .cell .cell) .cell) .cell), (9, .cols (.cols (.cols .cell .cell) .cell) .cell), (10, .cols (.cols .cell .cell) .cell)], []),
  ([(9, .cols (.cols (.cols .cell .cell) .cell) .cell), (10, .cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell)], [(452414, 3220158422, 8),
  (483116, 3211889337, 9), (505640, 3208735259, 9)]),
  ([(9, .cols .cell .cell), (10, .cols (.cols (.cols .cell .cell) .cell) .cell)], []),
  ([(7, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols (.cols .cell .cell) .cell), (10, .cols (.cols .cell .cell) .cell)], []),
  ([(10, .cols (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell)) (.cols .cell (.cols .cell .cell)))], []),
  ([(8, .cols .cell .cell), (9, .cols .cell .cell), (10, .cols (.cols .cell .cell) (.cols .cell .cell))], []),
  ([(7, .cols .cell .cell), (10, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([(9, .cols .cell .cell), (10, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell)], []),
  ([(10, .cols (.cols .cell (.cols (.cols .cell (.rows .cell .cell)) .cell)) (.cols .cell .cell))], []),
  ([(9, .cols .cell .cell), (10, .cols (.cols .cell .cell) .cell)], []),
  ([(6, .cols (.cols .cell .cell) .cell), (7, .cols .cell .cell), (10, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(1650499, 3221364622, 7)]),
  ([(3, .cols .cell (.cols .cell .cell)), (8, .cols (.cols .cell .cell) .cell), (9, .cols .cell .cell), (10, .cols (.cols (.cols .cell .cell) .cell)
  .cell)], [(1795924, 3225912717, 6)]),
  ([(7, .cols .cell .cell), (9, .cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell), (10, .cols (.cols .cell (.cols .cell .cell)) (.cols .cell
  .cell))], [(1937195, 3208554772, 9)]),
  ([(9, .cols .cell (.cols .cell .cell)), (10, .cols (.cols (.cols (.cols .cell (.rows (.rows (.rows .cell .cell) .cell) .cell)) .cell) .cell) (.cols
  (.cols .cell .cell) .cell))], [])]

theorem run12_8Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 4 33 10 6 7 129087 0 12 6 4096 1823 1943 [(3, 0), (4, 0), (5, 0), (6,
  0), (6, 1), (6, 2), (6, 3), (6, 4)] [(4, 5), (3, 5)] run12_8Hard run12_8Cuts 0 16 = true := by decide +kernel

theorem run12_8Table : hardAll true 76 0 run12_8Hard = true := by decide +kernel

theorem run12_8Codes : codes true 76 0 run12_8Cuts = true := by decide +kernel

def run12_9Hard : List Nat := []

def run12_9Cuts : Marks := [([], [(75760, 3270462331, 1)]),
  ([(23, .cols .cell .cell)], []),
  ([], []),
  ([], [(409535, 3250081056, 19)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1646508, 3246127876, 23)]),
  ([], []),
  ([], []),
  ([], [])]

theorem run12_9Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 3 33 10 6 7 129087 0 12 6 4096 1943 2034 [(6, 0), (6, 1), (6, 2), (6,
  3)] [(3, 4), (2, 9), (1, 10), (0, 3)] run12_9Hard run12_9Cuts 0 16 = true := by decide +kernel

theorem run12_9Table : hardAll true 76 0 run12_9Hard = true := by decide +kernel

theorem run12_9Codes : codes true 76 0 run12_9Cuts = true := by decide +kernel

def run12_10Hard : List Nat := []

def run12_10Cuts : Marks := [([], []),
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

theorem run12_10Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 0 33 10 6 7 129087 0 12 6 4096 2034 2048 [(6, 0)] [(0, 14)]
  run12_10Hard run12_10Cuts 0 16 = true := by decide +kernel

theorem run12_10Table : hardAll true 76 0 run12_10Hard = true := by decide +kernel

theorem run12_10Codes : codes true 76 0 run12_10Cuts = true := by decide +kernel

def run12_11Hard : List Nat := []

def run12_11Cuts : Marks := [([], []),
  ([(2, .cols .cell .cell)], []),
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

theorem run12_11Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 2 33 10 6 7 129087 0 12 6 4096 1 43 [(6, 0), (6, 1), (6, 2)] [(0, 16),
  (1, 9), (2, 2)] run12_11Hard run12_11Cuts 16 32 = true := by decide +kernel

theorem run12_11Table : hardAll true 76 0 run12_11Hard = true := by decide +kernel

theorem run12_11Codes : codes true 76 0 run12_11Cuts = true := by decide +kernel

def run12_12Hard : List Nat := []

def run12_12Cuts : Marks := [([], [(2117718, 1107353563, 13)]),
  ([(14, .cols .cell .cell)], []),
  ([], [(2422863, 1107917174, 13)]),
  ([], []),
  ([], [(2727997, 1109937395, 17)]),
  ([], []),
  ([], [(2957423, 1104618007, 9)]),
  ([(14, .cols .cell .cell)], []),
  ([(14, .cols .cell .cell)], []),
  ([(14, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run12_12Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 4 33 10 6 7 129087 0 12 6 4096 43 239 [(6, 2), (6, 3), (6, 4)] [(2,
  7), (3, 9), (4, 6)] run12_12Hard run12_12Cuts 16 32 = true := by decide +kernel

theorem run12_12Table : hardAll true 76 0 run12_12Hard = true := by decide +kernel

theorem run12_12Codes : codes true 76 0 run12_12Cuts = true := by decide +kernel

end AsIf.Digamma
