import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades runH, run0. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def runH_47Hard : List Nat := []

def runH_47Cuts : Marks := [([], [])]

theorem runH_47Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 5 33 10 30 6 16384 9 3 0 0 16776832 16777172 [(0, 2), (0, 3), (0, 4),
  (0, 5)] [(5, 2), (4, 10), (3, 10), (2, 9)] runH_47Hard runH_47Cuts 0 1 = true := by decide +kernel

theorem runH_47Table : hardAll true 63 8388608 runH_47Hard = true := by decide +kernel

theorem runH_47Codes : codes true 63 8388608 runH_47Cuts = true := by decide +kernel

def runH_48Hard : List Nat := []

def runH_48Cuts : Marks := [([], [])]

theorem runH_48Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 2 33 10 30 6 16384 9 3 0 0 16777172 16777216 [(0, 0), (0, 1), (0, 2)]
  [(2, 1), (1, 10), (0, 20)] runH_48Hard runH_48Cuts 0 1 = true := by decide +kernel

theorem runH_48Table : hardAll true 63 8388608 runH_48Hard = true := by decide +kernel

theorem runH_48Codes : codes true 63 8388608 runH_48Cuts = true := by decide +kernel

def run0_0Hard : List Nat := []

def run0_0Cuts : Marks := [([], [])]

theorem run0_0Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 2 33 10 22 5 16384 9 3 0 1 1 79 [(0, 0), (0, 1), (0, 2)] [(0, 18), (1,
  10), (2, 10)] run0_0Hard run0_0Cuts 0 1 = true := by decide +kernel

theorem run0_0Table : hardAll true 64 0 run0_0Hard = true := by decide +kernel

theorem run0_0Codes : codes true 64 0 run0_0Cuts = true := by decide +kernel

def run0_1Hard : List Nat := []

def run0_1Cuts : Marks := [([], [])]

theorem run0_1Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 6 33 10 22 5 16384 9 3 0 1 79 1151 [(0, 3), (0, 4), (0, 5), (0, 6)] [(3,
  10), (4, 10), (5, 10), (6, 8)] run0_1Hard run0_1Cuts 0 1 = true := by decide +kernel

theorem run0_1Table : hardAll true 64 0 run0_1Hard = true := by decide +kernel

theorem run0_1Codes : codes true 64 0 run0_1Cuts = true := by decide +kernel

def run0_2Hard : List Nat := []

def run0_2Cuts : Marks := [([], [])]

theorem run0_2Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 10 33 10 22 5 16384 9 3 0 1 1151 15359 [(0, 6), (0, 7), (0, 8), (0, 9),
  (0, 10)] [(6, 2), (7, 10), (8, 10), (9, 10), (10, 5)] run0_2Hard run0_2Cuts 0 1 = true := by decide +kernel

theorem run0_2Table : hardAll true 64 0 run0_2Hard = true := by decide +kernel

theorem run0_2Codes : codes true 64 0 run0_2Cuts = true := by decide +kernel

def run0_3Hard : List Nat := []

def run0_3Cuts : Marks := [([], [(40013, 1129451175, 14), (84617, 1120342151, 3), (109901, 1117351688, 0)])]

theorem run0_3Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 13 33 10 22 5 16384 9 3 0 1 15359 114687 [(0, 10), (0, 11), (0, 12), (0,
  13)] [(10, 5), (11, 10), (12, 10), (13, 4)] run0_3Hard run0_3Cuts 0 1 = true := by decide +kernel

theorem run0_3Table : hardAll true 64 0 run0_3Hard = true := by decide +kernel

theorem run0_3Codes : codes true 64 0 run0_3Cuts = true := by decide +kernel

def run0_4Hard : List Nat := []

def run0_4Cuts : Marks := [([], [(122691, 1116308227, 16), (192063, 1110452059, 9), (316951, 1104564205, 1)])]

theorem run0_4Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 14 33 10 22 5 16384 9 3 0 1 114687 344063 [(0, 13), (0, 14)] [(13, 6),
  (14, 11)] run0_4Hard run0_4Cuts 0 1 = true := by decide +kernel

theorem run0_4Table : hardAll true 64 0 run0_4Hard = true := by decide +kernel

theorem run0_4Codes : codes true 64 0 run0_4Cuts = true := by decide +kernel

def run0_5Hard : List Nat := []

def run0_5Cuts : Marks := [([(1, .cols (.cols .cell .cell) .cell), (11, .cols .cell (.cols .cell .cell))], [])]

theorem run0_5Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 14 33 10 22 5 16384 9 3 0 1 344063 557055 [(0, 12), (0, 13), (0, 14)]
  [(14, 13)] run0_5Hard run0_5Cuts 0 1 = true := by decide +kernel

theorem run0_5Table : hardAll true 64 0 run0_5Hard = true := by decide +kernel

theorem run0_5Codes : codes true 64 0 run0_5Cuts = true := by decide +kernel

def run0_6Hard : List Nat := []

def run0_6Cuts : Marks := [([], [(613576, 1096704685, 12), (643192, 1096034554, 10), (709459, 1094734658, 6), (762494, 1093854205, 3)])]

theorem run0_6Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 14 33 10 22 5 16384 9 3 0 1 557055 819199 [(0, 14)] [(14, 16)]
  run0_6Hard run0_6Cuts 0 1 = true := by decide +kernel

theorem run0_6Table : hardAll true 64 0 run0_6Hard = true := by decide +kernel

theorem run0_6Codes : codes true 64 0 run0_6Cuts = true := by decide +kernel

def run0_7Hard : List Nat := []

def run0_7Cuts : Marks := [([], [])]

theorem run0_7Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 14 33 10 22 5 16384 9 3 0 1 819199 1081343 [(0, 14)] [(14, 16)]
  run0_7Hard run0_7Cuts 0 1 = true := by decide +kernel

theorem run0_7Table : hardAll true 64 0 run0_7Hard = true := by decide +kernel

theorem run0_7Codes : codes true 64 0 run0_7Cuts = true := by decide +kernel

def run0_8Hard : List Nat := []

def run0_8Cuts : Marks := [([], [(1081804, 1090158451, 15), (1119074, 1089590689, 13), (1238778, 1087986943, 6)])]

theorem run0_8Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 14 33 10 22 5 16384 9 3 0 1 1081343 1343487 [(0, 14)] [(14, 16)]
  run0_8Hard run0_8Cuts 0 1 = true := by decide +kernel

theorem run0_8Table : hardAll true 64 0 run0_8Hard = true := by decide +kernel

theorem run0_8Codes : codes true 64 0 run0_8Cuts = true := by decide +kernel

def run0_9Hard : List Nat := []

def run0_9Cuts : Marks := [([], [(1378896, 1086443439, 13), (1455646, 1085715095, 9), (1480314, 1085495708, 7), (1536412, 1085020680, 4)])]

theorem run0_9Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 14 33 10 22 5 16384 9 3 0 1 1343487 1605631 [(0, 14)] [(14, 16)]
  run0_9Hard run0_9Cuts 0 1 = true := by decide +kernel

theorem run0_9Table : hardAll true 64 0 run0_9Hard = true := by decide +kernel

theorem run0_9Codes : codes true 64 0 run0_9Cuts = true := by decide +kernel

def run0_10Hard : List Nat := []

def run0_10Cuts : Marks := [([], [(1747434, 1083480702, 7)])]

theorem run0_10Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 14 33 10 22 5 16384 9 3 0 1 1605631 1867775 [(0, 14)] [(14, 16)]
  run0_10Hard run0_10Cuts 0 1 = true := by decide +kernel

theorem run0_10Table : hardAll true 64 0 run0_10Hard = true := by decide +kernel

theorem run0_10Codes : codes true 64 0 run0_10Cuts = true := by decide +kernel

def run0_11Hard : List Nat := []

def run0_11Cuts : Marks := [([(1, .cols .cell (.cols .cell .cell))], [])]

theorem run0_11Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 14 33 10 22 5 16384 9 3 0 1 1867775 2113535 [(0, 12), (0, 13), (0, 14)]
  [(14, 15)] run0_11Hard run0_11Cuts 0 1 = true := by decide +kernel

theorem run0_11Table : hardAll true 64 0 run0_11Hard = true := by decide +kernel

theorem run0_11Codes : codes true 64 0 run0_11Cuts = true := by decide +kernel

def run0_12Hard : List Nat := []

def run0_12Cuts : Marks := [([], [(2192470, 1080049225, 11), (2219055, 1079813910, 9)])]

theorem run0_12Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 14 33 10 22 5 16384 9 3 0 1 2113535 2375679 [(0, 14)] [(14, 16)]
  run0_12Hard run0_12Cuts 0 1 = true := by decide +kernel

theorem run0_12Table : hardAll true 64 0 run0_12Hard = true := by decide +kernel

theorem run0_12Codes : codes true 64 0 run0_12Cuts = true := by decide +kernel

def run0_13Hard : List Nat := []

def run0_13Cuts : Marks := [([], [])]

theorem run0_13Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 14 33 10 22 5 16384 9 3 0 1 2375679 2637823 [(0, 14)] [(14, 16)]
  run0_13Hard run0_13Cuts 0 1 = true := by decide +kernel

theorem run0_13Table : hardAll true 64 0 run0_13Hard = true := by decide +kernel

theorem run0_13Codes : codes true 64 0 run0_13Cuts = true := by decide +kernel

def run0_14Hard : List Nat := []

def run0_14Cuts : Marks := [([], [(2798352, 1075539217, 6), (2835615, 1075306122, 3)])]

theorem run0_14Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 14 33 10 22 5 16384 9 3 0 1 2637823 2899967 [(0, 14)] [(14, 16)]
  run0_14Hard run0_14Cuts 0 1 = true := by decide +kernel

theorem run0_14Table : hardAll true 64 0 run0_14Hard = true := by decide +kernel

theorem run0_14Codes : codes true 64 0 run0_14Cuts = true := by decide +kernel

def run0_15Hard : List Nat := []

def run0_15Cuts : Marks := [([], [])]

theorem run0_15Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 14 33 10 22 5 16384 9 3 0 1 2899967 3162111 [(0, 14)] [(14, 16)]
  run0_15Hard run0_15Cuts 0 1 = true := by decide +kernel

theorem run0_15Table : hardAll true 64 0 run0_15Hard = true := by decide +kernel

theorem run0_15Codes : codes true 64 0 run0_15Cuts = true := by decide +kernel

def run0_16Hard : List Nat := []

def run0_16Cuts : Marks := [([], [(3199052, 1072665002, 13)])]

theorem run0_16Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 14 33 10 22 5 16384 9 3 0 1 3162111 3424255 [(0, 14)] [(14, 16)]
  run0_16Hard run0_16Cuts 0 1 = true := by decide +kernel

theorem run0_16Table : hardAll true 64 0 run0_16Hard = true := by decide +kernel

theorem run0_16Codes : codes true 64 0 run0_16Cuts = true := by decide +kernel

def run0_17Hard : List Nat := []

def run0_17Cuts : Marks := [([], [(3554661, 1068980175, 8), (3635148, 1068185187, 3)])]

theorem run0_17Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 14 33 10 22 5 16384 9 3 0 1 3424255 3686399 [(0, 14)] [(14, 16)]
  run0_17Hard run0_17Cuts 0 1 = true := by decide +kernel

theorem run0_17Table : hardAll true 64 0 run0_17Hard = true := by decide +kernel

theorem run0_17Codes : codes true 64 0 run0_17Cuts = true := by decide +kernel

def run0_18Hard : List Nat := [3838653]

def run0_18Cuts : Marks := [([], [(3840665, 1066198748, 6)])]

theorem run0_18Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 14 33 10 22 5 16384 9 3 0 1 3686399 3948543 [(0, 14)] [(14, 16)]
  run0_18Hard run0_18Cuts 0 1 = true := by decide +kernel

theorem run0_18Table : hardAll true 64 0 run0_18Hard = true := by decide +kernel

theorem run0_18Codes : codes true 64 0 run0_18Cuts = true := by decide +kernel

def run0_19Hard : List Nat := []

def run0_19Cuts : Marks := [([], [(3953554, 1064900391, 15)])]

theorem run0_19Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 14 33 10 22 5 16384 9 3 0 1 3948543 4210687 [(0, 14)] [(14, 16)]
  run0_19Hard run0_19Cuts 0 1 = true := by decide +kernel

theorem run0_19Table : hardAll true 64 0 run0_19Hard = true := by decide +kernel

theorem run0_19Codes : codes true 64 0 run0_19Cuts = true := by decide +kernel

def run0_20Hard : List Nat := []

def run0_20Cuts : Marks := [([(4, .cols (.cols .cell (.cols .cell .cell)) .cell)], [(4225112, 1059795046, 13), (4252072, 1059289098, 11)])]

theorem run0_20Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 14 33 10 22 5 16384 9 3 0 1 4210687 4440063 [(0, 11), (0, 12), (0, 13),
  (0, 14)] [(14, 14)] run0_20Hard run0_20Cuts 0 1 = true := by decide +kernel

theorem run0_20Table : hardAll true 64 0 run0_20Hard = true := by decide +kernel

theorem run0_20Codes : codes true 64 0 run0_20Cuts = true := by decide +kernel

def run0_21Hard : List Nat := []

def run0_21Cuts : Marks := [([], [(4610806, 1047446458, 4), (4613274, 1047256199, 4), (4622794, 1046521737, 3), (4626381, 1046244766, 3), (4655664, 1043978706, 1)])]

theorem run0_21Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 14 33 10 22 5 16384 9 3 0 1 4440063 4685823 [(0, 14)] [(14, 15)]
  run0_21Hard run0_21Cuts 0 1 = true := by decide +kernel

theorem run0_21Table : hardAll true 64 0 run0_21Hard = true := by decide +kernel

theorem run0_21Codes : codes true 64 0 run0_21Cuts = true := by decide +kernel

def run0_22Hard : List Nat := []

def run0_22Cuts : Marks := [([(1, .cols .cell (.cols .cell (.cols .cell .cell))), (2, .cols (.cols .cell (.cols .cell .cell)) (.cols (.cols (.cols .cell .cell) .cell) (.cols
  .cell .cell))), (3, .cols .cell .cell), (4, .cols .cell .cell), (5, .cols (.cols (.cols .cell (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell)
  .cell)) .cell) .cell), (6, .cell)], [(4693783, 1041014840, 5), (4719963, 1037751434, 3), (4729289, 1036290081, 3), (4732120, 1035846038, 3),
  (4735080, 1035381540, 2), (4735562, 1035305882, 2), (4751131, 1032858782, 2), (4755316, 1032199902, 1), (4764265, 1029780032, 1), (4764437,
  1029725770, 1), (4766408, 1029103850, 1), (4777908, 1025470928, 0), (4779402, 1024998423, 0), (4781982, 1024182157, 0)])]

theorem run0_22Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 14 33 10 22 5 16384 9 3 0 1 4685823 4784127 [(0, 7), (0, 8), (0, 9),
  (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(14, 6)] run0_22Hard run0_22Cuts 0 1 = true := by decide +kernel

theorem run0_22Table : hardAll true 64 0 run0_22Hard = true := by decide +kernel

theorem run0_22Codes : codes true 64 0 run0_22Cuts = true := by decide +kernel

end AsIf.Digamma
