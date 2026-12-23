import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run0, run1. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run0_42Hard : List Nat := []

def run0_42Cuts : Marks := [([], [])]

theorem run0_42Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 8 33 10 22 5 16384 9 3 0 1 8384767 8388335 [(0, 4), (0, 5), (0, 6), (0,
  7), (0, 8)] [(8, 5), (7, 10), (6, 10), (5, 10), (4, 3)] run0_42Hard run0_42Cuts 0 1 = true := by decide +kernel

theorem run0_42Table : hardAll true 64 0 run0_42Hard = true := by decide +kernel

theorem run0_42Codes : codes true 64 0 run0_42Cuts = true := by decide +kernel

def run0_43Hard : List Nat := []

def run0_43Cuts : Marks := [([], [])]

theorem run0_43Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 4 33 10 22 5 16384 9 3 0 1 8388335 8388589 [(0, 1), (0, 2), (0, 3), (0,
  4)] [(4, 7), (3, 10), (2, 10), (1, 11)] run0_43Hard run0_43Cuts 0 1 = true := by decide +kernel

theorem run0_43Table : hardAll true 64 0 run0_43Hard = true := by decide +kernel

theorem run0_43Codes : codes true 64 0 run0_43Cuts = true := by decide +kernel

def run0_44Hard : List Nat := []

def run0_44Cuts : Marks := [([], [])]

theorem run0_44Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 0 33 10 22 5 16384 9 3 0 1 8388589 8388608 [(0, 0)] [(0, 19)]
  run0_44Hard run0_44Cuts 0 1 = true := by decide +kernel

theorem run0_44Table : hardAll true 64 0 run0_44Hard = true := by decide +kernel

theorem run0_44Codes : codes true 64 0 run0_44Cuts = true := by decide +kernel

def run1_0Hard : List Nat := []

def run1_0Cuts : Marks := [([], []),
  ([], [])]

theorem run1_0Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 2 33 11 19 6 8192 9 3 0 2 1 43 [(0, 0), (0, 1), (0, 2)] [(0, 18), (1,
  10), (2, 1)] run1_0Hard run1_0Cuts 0 2 = true := by decide +kernel

theorem run1_0Table : hardAll true 65 0 run1_0Hard = true := by decide +kernel

theorem run1_0Codes : codes true 65 0 run1_0Cuts = true := by decide +kernel

def run1_1Hard : List Nat := []

def run1_1Cuts : Marks := [([], []),
  ([], [])]

theorem run1_1Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 4 33 11 19 6 8192 9 3 0 2 43 319 [(0, 2), (0, 3), (0, 4)] [(2, 9), (3,
  10), (4, 10)] run1_1Hard run1_1Cuts 0 2 = true := by decide +kernel

theorem run1_1Table : hardAll true 65 0 run1_1Hard = true := by decide +kernel

theorem run1_1Codes : codes true 65 0 run1_1Cuts = true := by decide +kernel

def run1_2Hard : List Nat := []

def run1_2Cuts : Marks := [([], []),
  ([], [])]

theorem run1_2Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 7 33 11 19 6 8192 9 3 0 2 319 2431 [(0, 5), (0, 6), (0, 7)] [(5, 10),
  (6, 10), (7, 9)] run1_2Hard run1_2Cuts 0 2 = true := by decide +kernel

theorem run1_2Table : hardAll true 65 0 run1_2Hard = true := by decide +kernel

theorem run1_2Codes : codes true 65 0 run1_2Cuts = true := by decide +kernel

def run1_3Hard : List Nat := []

def run1_3Cuts : Marks := [([(5, .cols .cell .cell)], []),
  ([], [])]

theorem run1_3Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 10 33 11 19 6 8192 9 3 0 2 2431 16383 [(0, 7), (0, 8), (0, 9), (0, 10)]
  [(7, 1), (8, 10), (9, 10), (10, 6)] run1_3Hard run1_3Cuts 0 2 = true := by decide +kernel

theorem run1_3Table : hardAll true 65 0 run1_3Hard = true := by decide +kernel

theorem run1_3Codes : codes true 65 0 run1_3Cuts = true := by decide +kernel

def run1_4Hard : List Nat := []

def run1_4Cuts : Marks := [([], [(50037, 1118399665, 4), (69206, 1115024539, 0)]),
  ([], [(4263083, 1115210157, 0)])]

theorem run1_4Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 12 33 11 19 6 8192 9 3 0 2 16383 69631 [(0, 10), (0, 11), (0, 12)] [(10,
  4), (11, 10), (12, 7)] run1_4Hard run1_4Cuts 0 2 = true := by decide +kernel

theorem run1_4Table : hardAll true 65 0 run1_4Hard = true := by decide +kernel

theorem run1_4Codes : codes true 65 0 run1_4Cuts = true := by decide +kernel

def run1_5Hard : List Nat := []

def run1_5Cuts : Marks := [([(3, .cols .cell .cell), (9, .cols .cell .cell)], []),
  ([], [(4289258, 1110798494, 8)])]

theorem run1_5Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 69631 163839 [(0, 12), (0, 13)] [(12, 3),
  (13, 10)] run1_5Hard run1_5Cuts 0 2 = true := by decide +kernel

theorem run1_5Table : hardAll true 65 0 run1_5Hard = true := by decide +kernel

theorem run1_5Codes : codes true 65 0 run1_5Cuts = true := by decide +kernel

def run1_6Hard : List Nat := []

def run1_6Cuts : Marks := [([], [(193309, 1102308386, 9)]),
  ([], [(4379837, 1102960218, 10)])]

theorem run1_6Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 163839 270335 [(0, 13)] [(13, 13)] run1_6Hard
  run1_6Cuts 0 2 = true := by decide +kernel

theorem run1_6Table : hardAll true 65 0 run1_6Hard = true := by decide +kernel

theorem run1_6Codes : codes true 65 0 run1_6Cuts = true := by decide +kernel

def run1_7Hard : List Nat := []

def run1_7Cuts : Marks := [([], []),
  ([(4, .cols .cell .cell)], [(4568586, 1094914958, 0)])]

theorem run1_7Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 270335 376831 [(0, 12), (0, 13)] [(13, 13)]
  run1_7Hard run1_7Cuts 0 2 = true := by decide +kernel

theorem run1_7Table : hardAll true 65 0 run1_7Hard = true := by decide +kernel

theorem run1_7Codes : codes true 65 0 run1_7Cuts = true := by decide +kernel

def run1_8Hard : List Nat := []

def run1_8Cuts : Marks := [([], [(448999, 1092564596, 4)]),
  ([], [(4640274, 1092970946, 4)])]

theorem run1_8Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 376831 483327 [(0, 13)] [(13, 13)] run1_8Hard
  run1_8Cuts 0 2 = true := by decide +kernel

theorem run1_8Table : hardAll true 65 0 run1_8Hard = true := by decide +kernel

theorem run1_8Codes : codes true 65 0 run1_8Cuts = true := by decide +kernel

def run1_9Hard : List Nat := []

def run1_9Cuts : Marks := [([], [(530488, 1090998763, 7), (561480, 1090516348, 3)]),
  ([], [(4713845, 1091517374, 8)])]

theorem run1_9Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 483327 589823 [(0, 13)] [(13, 13)] run1_9Hard
  run1_9Cuts 0 2 = true := by decide +kernel

theorem run1_9Table : hardAll true 65 0 run1_9Hard = true := by decide +kernel

theorem run1_9Codes : codes true 65 0 run1_9Cuts = true := by decide +kernel

def run1_10Hard : List Nat := []

def run1_10Cuts : Marks := [([], []),
  ([], [(4813514, 1089634062, 9)])]

theorem run1_10Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 589823 696319 [(0, 13)] [(13, 13)]
  run1_10Hard run1_10Cuts 0 2 = true := by decide +kernel

theorem run1_10Table : hardAll true 65 0 run1_10Hard = true := by decide +kernel

theorem run1_10Codes : codes true 65 0 run1_10Cuts = true := by decide +kernel

def run1_11Hard : List Nat := []

def run1_11Cuts : Marks := [([], []),
  ([], [(4921064, 1087360173, 9)])]

theorem run1_11Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 696319 802815 [(0, 13)] [(13, 13)]
  run1_11Hard run1_11Cuts 0 2 = true := by decide +kernel

theorem run1_11Table : hardAll true 65 0 run1_11Hard = true := by decide +kernel

theorem run1_11Codes : codes true 65 0 run1_11Cuts = true := by decide +kernel

def run1_12Hard : List Nat := []

def run1_12Cuts : Marks := [([], []),
  ([], [(5049835, 1085328193, 6)])]

theorem run1_12Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 802815 909311 [(0, 13)] [(13, 13)]
  run1_12Hard run1_12Cuts 0 2 = true := by decide +kernel

theorem run1_12Table : hardAll true 65 0 run1_12Hard = true := by decide +kernel

theorem run1_12Codes : codes true 65 0 run1_12Cuts = true := by decide +kernel

def run1_13Hard : List Nat := []

def run1_13Cuts : Marks := [([], []),
  ([], [])]

theorem run1_13Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 909311 1015807 [(0, 13)] [(13, 13)]
  run1_13Hard run1_13Cuts 0 2 = true := by decide +kernel

theorem run1_13Table : hardAll true 65 0 run1_13Hard = true := by decide +kernel

theorem run1_13Codes : codes true 65 0 run1_13Cuts = true := by decide +kernel

def run1_14Hard : List Nat := []

def run1_14Cuts : Marks := [([], [(1099855, 1081838761, 2)]),
  ([], [])]

theorem run1_14Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 1015807 1122303 [(0, 13)] [(13, 13)]
  run1_14Hard run1_14Cuts 0 2 = true := by decide +kernel

theorem run1_14Table : hardAll true 65 0 run1_14Hard = true := by decide +kernel

theorem run1_14Codes : codes true 65 0 run1_14Cuts = true := by decide +kernel

def run1_15Hard : List Nat := []

def run1_15Cuts : Marks := [([], [(1158857, 1080820072, 7)]),
  ([(8, .cols (.cols (.cols .cell .cell) .cell) .cell)], [])]

theorem run1_15Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 1122303 1220607 [(0, 10), (0, 11), (0, 12),
  (0, 13)] [(13, 12)] run1_15Hard run1_15Cuts 0 2 = true := by decide +kernel

theorem run1_15Table : hardAll true 65 0 run1_15Hard = true := by decide +kernel

theorem run1_15Codes : codes true 65 0 run1_15Cuts = true := by decide +kernel

def run1_16Hard : List Nat := []

def run1_16Cuts : Marks := [([], [(1292359, 1078774625, 4), (1294039, 1078750803, 4), (1296262, 1078719346, 3)]),
  ([], [(5477180, 1080178636, 5)])]

theorem run1_16Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 1220607 1327103 [(0, 13)] [(13, 13)]
  run1_16Hard run1_16Cuts 0 2 = true := by decide +kernel

theorem run1_16Table : hardAll true 65 0 run1_16Hard = true := by decide +kernel

theorem run1_16Codes : codes true 65 0 run1_16Cuts = true := by decide +kernel

def run1_17Hard : List Nat := []

def run1_17Cuts : Marks := [([], []),
  ([], [])]

theorem run1_17Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 1327103 1433599 [(0, 13)] [(13, 13)]
  run1_17Hard run1_17Cuts 0 2 = true := by decide +kernel

theorem run1_17Table : hardAll true 65 0 run1_17Hard = true := by decide +kernel

theorem run1_17Codes : codes true 65 0 run1_17Cuts = true := by decide +kernel

def run1_18Hard : List Nat := []

def run1_18Cuts : Marks := [([], []),
  ([], [(5685090, 1077458113, 6), (5685200, 1077456797, 6)])]

theorem run1_18Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 1433599 1540095 [(0, 13)] [(13, 13)]
  run1_18Hard run1_18Cuts 0 2 = true := by decide +kernel

theorem run1_18Table : hardAll true 65 0 run1_18Hard = true := by decide +kernel

theorem run1_18Codes : codes true 65 0 run1_18Cuts = true := by decide +kernel

def run1_19Hard : List Nat := []

def run1_19Cuts : Marks := [([], [(1627130, 1074662581, 2)]),
  ([], [(5745097, 1076755427, 11)])]

theorem run1_19Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 1540095 1646591 [(0, 13)] [(13, 13)]
  run1_19Hard run1_19Cuts 0 2 = true := by decide +kernel

theorem run1_19Table : hardAll true 65 0 run1_19Hard = true := by decide +kernel

theorem run1_19Codes : codes true 65 0 run1_19Cuts = true := by decide +kernel

def run1_20Hard : List Nat := []

def run1_20Cuts : Marks := [([(5, .cols (.cols .cell .cell) .cell)], [(1654223, 1074370583, 12)]),
  ([], [(5865991, 1075418733, 9)])]

theorem run1_20Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 1646591 1753087 [(0, 11), (0, 12), (0, 13)]
  [(13, 13)] run1_20Hard run1_20Cuts 0 2 = true := by decide +kernel

theorem run1_20Table : hardAll true 65 0 run1_20Hard = true := by decide +kernel

theorem run1_20Codes : codes true 65 0 run1_20Cuts = true := by decide +kernel

def run1_21Hard : List Nat := []

def run1_21Cuts : Marks := [([], [(1811387, 1071756134, 5)]),
  ([], [(5990160, 1074128154, 7)])]

theorem run1_21Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 1753087 1859583 [(0, 13)] [(13, 13)]
  run1_21Hard run1_21Cuts 0 2 = true := by decide +kernel

theorem run1_21Table : hardAll true 65 0 run1_21Hard = true := by decide +kernel

theorem run1_21Codes : codes true 65 0 run1_21Cuts = true := by decide +kernel

def run1_22Hard : List Nat := []

def run1_22Cuts : Marks := [([], []),
  ([], [])]

theorem run1_22Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 1859583 1966079 [(0, 13)] [(13, 13)]
  run1_22Hard run1_22Cuts 0 2 = true := by decide +kernel

theorem run1_22Table : hardAll true 65 0 run1_22Hard = true := by decide +kernel

theorem run1_22Codes : codes true 65 0 run1_22Cuts = true := by decide +kernel

def run1_23Hard : List Nat := []

def run1_23Cuts : Marks := [([], [(1993169, 1068206276, 9)]),
  ([], [(6255271, 1069311720, 1)])]

theorem run1_23Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 1966079 2072575 [(0, 13)] [(13, 13)]
  run1_23Hard run1_23Cuts 0 2 = true := by decide +kernel

theorem run1_23Table : hardAll true 65 0 run1_23Hard = true := by decide +kernel

theorem run1_23Codes : codes true 65 0 run1_23Cuts = true := by decide +kernel

def run1_24Hard : List Nat := []

def run1_24Cuts : Marks := [([], [(2126444, 1065659594, 6), (2163814, 1064537858, 1)]),
  ([], [])]

theorem run1_24Sweep : Plane.slim ⟨100, 714, 290, 156, 11, 22, 854, byParts⟩ 6 13 33 11 19 6 8192 9 3 0 2 2072575 2179071 [(0, 13)] [(13, 13)]
  run1_24Hard run1_24Cuts 0 2 = true := by decide +kernel

theorem run1_24Table : hardAll true 65 0 run1_24Hard = true := by decide +kernel

theorem run1_24Codes : codes true 65 0 run1_24Cuts = true := by decide +kernel

end AsIf.Digamma
