import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run6. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run6_7Hard : List Nat := []

def run6_7Cuts : Marks := [([], []),
  ([], [(468813, 1079815284, 5)]),
  ([], []),
  ([], []),
  ([], [(1123778, 1080244370, 5)]),
  ([], []),
  ([(8, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([(8, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], [(3100304, 1077245447, 0)]),
  ([], []),
  ([], [(3623346, 1077924824, 0)]),
  ([], []),
  ([], [])]

theorem run6_7Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 11 33 11 8 7 133119 0 6 1 64 69631 86015 [(1, 9), (1, 10), (1, 11)]
  [(11, 8)] run6_7Hard run6_7Cuts 0 16 = true := by decide +kernel

theorem run6_7Table : hardAll true 70 0 run6_7Hard = true := by decide +kernel

theorem run6_7Codes : codes true 70 0 run6_7Cuts = true := by decide +kernel

def run6_8Hard : List Nat := [3899767]

def run6_8Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(1, .cols .cell (.cols (.cols (.cols (.rows .cell .cell) .cell) .cell) .cell)), (5, .cols .cell .cell)], []),
  ([], [(1796812, 1073278498, 3)]),
  ([(1, .cols .cell .cell)], [(2059471, 1072968272, 3)]),
  ([(3, .cols .cell .cell)], []),
  ([(4, .cols (.cols .cell .cell) .cell)], [(2590650, 1065008043, 0)]),
  ([], []),
  ([], []),
  ([(3, .cols .cell .cell)], [(3372441, 1071545972, 2)]),
  ([], []),
  ([], []),
  ([], [])]

theorem run6_8Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 11 33 11 8 7 133119 0 6 1 64 86015 100351 [(0, 7), (1, 7), (1, 8), (1,
  9), (1, 10), (1, 11)] [(11, 7)] run6_8Hard run6_8Cuts 0 16 = true := by decide +kernel

theorem run6_8Table : hardAll true 70 0 run6_8Hard = true := by decide +kernel

theorem run6_8Codes : codes true 70 0 run6_8Cuts = true := by decide +kernel

def run6_9Hard : List Nat := []

def run6_9Cuts : Marks := [([], [(233215, 1054064572, 0)]),
  ([], [(494658, 1058137134, 0)]),
  ([], [(626350, 1056049473, 0)]),
  ([], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols (.rows .cell .cell) .cell))))], [(1149014, 1062224320, 0), (1149983, 1059426733, 0)]),
  ([(1, .cols .cell .cell)], []),
  ([(1, .cols .cell .cell)], []),
  ([], []),
  ([], [(2198923, 1060074972, 0)]),
  ([], [(2460222, 1062980257, 0)]),
  ([(1, .cols (.cols .cell .cell) .cell)], [(2722283, 1063617551, 0), (2853696, 1062823866, 0), (2854701, 1059796502, 0)]),
  ([], []),
  ([(1, .cols (.cols (.cols .cell (.cols (.rows (.cols .cell .cell) .cell) .cell)) .cell) (.cols .cell .cell))], []),
  ([], [(3641235, 1060607349, 0)]),
  ([], []),
  ([], [])]

theorem run6_9Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 11 33 11 8 7 133119 0 6 1 64 100351 102399 [(0, 6), (0, 7), (1, 7), (1,
  8), (1, 9), (1, 10), (1, 11)] [(11, 1)] run6_9Hard run6_9Cuts 0 16 = true := by decide +kernel

theorem run6_9Table : hardAll true 70 0 run6_9Hard = true := by decide +kernel

theorem run6_9Codes : codes true 70 0 run6_9Cuts = true := by decide +kernel

def run6_10Hard : List Nat := [366465]

def run6_10Cuts : Marks := [([(1, .cols .cell (.cols (.cols (.cols (.rows .cell .cell) .cell) (.cols (.rows .cell .cell) .cell)) (.cols (.cols (.rows .cell .cell) (.rows (.cols
  .cell (.cols .cell (.cols (.cols .cell .cell) (.cols (.cols (.cols .cell (.cols .gone .cell)) (.cols (.cols .cell .cell) .cell)) (.cols .cell
  .cell))))) (.cols .cell .cell))) (.cols (.rows (.cols (.cols (.cols (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell) .cell) .cell)
  (.cols .cell .cell)) (.cols (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell
  (.cols .cell .gone)) (.cols (.cols .cell .cell) .cell))))) (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols .cell .cell))
  (.cols .cell .cell)) (.cols .cell .cell)))) (.rows (.cols .cell .cell) (.cols (.cols .cell .cell) .cell))))))], [(104068, 1018777168, 0), (104148,
  1002783487, 0), (104170, 985448044, 0), (104175, 969983621, 0), (104177, 3080457594, 0), (104202, 3148577660, 0), (104236, 3158976357, 0), (235020,
  1031807207, 0), (235320, 968283104, 0), (235322, 3096634970, 0), (235325, 3124170148, 0), (235467, 3170530935, 0)]),
  ([(1, .cols .cell (.cols (.cols .cell (.cols (.rows .cell (.cols .cell .cell)) .cell)) (.cols (.cols (.rows (.cols .cell .cell) .cell) (.rows .cell
  .cell)) (.cols (.rows (.cols .cell (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)))) .cell) (.rows (.cols (.cols (.cols
  (.cols (.cols (.cols .cell (.cols .gone .cell)) (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell .cell)) (.cols (.cols
  .cell (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols (.cols (.cols (.cols .cell (.cols .cell (.cols
  .cell .cell))) (.cols (.cols (.cols .gone .cell) .cell) (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell)))) (.cols
  (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) .cell)))))))))], [(366408, 1011095089, 0), (366461, 979143271, 0), (366466, 3109852598,
  0), (497592, 995039974, 0), (497598, 989342084, 0), (497603, 979073734, 0), (497607, 3070484117, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols (.cols .cell (.rows .cell .cell)) (.cols (.rows .cell .cell) (.rows (.cols .cell (.cols .cell (.cols .cell
  (.cols .cell (.cols .cell (.cols .cell .cell)))))) .cell)))))], [(628733, 994770147, 0)]),
  ([(1, .cols (.cols .cell .cell) (.cols (.cols (.cols (.rows (.cols (.cols .cell .cell) .cell) .cell) .cell) .cell) (.cols .cell (.cols (.rows (.cols
  .cell .cell) .cell) (.rows .cell (.cols .cell (.cols .cell .cell)))))))], [(890701, 1032625420, 0), (1021625, 1038639949, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols (.cols .cell (.rows .cell .cell)) .cell)))], [(1283846, 1040150844, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols (.rows (.cols .cell (.cols .cell (.cols .cell .cell))) .cell) .cell))))], [(1415052, 1038175424,
  0), (1545770, 1045011746, 0)])]

theorem run6_10Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 10 33 11 8 7 133119 0 6 1 64 102399 104447 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (1, 10)] [(11, 1)] run6_10Hard run6_10Cuts 0 6 = true := by decide +kernel

theorem run6_10Table : hardAll true 70 0 run6_10Hard = true := by decide +kernel

theorem run6_10Codes : codes true 70 0 run6_10Cuts = true := by decide +kernel

def run6_11Hard : List Nat := []

def run6_11Cuts : Marks := [([(1, .cols .cell (.cols (.cols .cell (.cols .cell (.rows (.cols (.cols .cell .cell) .cell) .cell))) (.cols (.cols .cell .cell) .cell)))], [(1676282,
  1051031287, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], []),
  ([(1, .cols .cell (.cols .cell .cell))], [(2330733, 1057999071, 0)]),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([(1, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols .cell .cell))], [(2724655, 1055681722, 0)]),
  ([(1, .cols .cell (.cols (.cols .cell .cell) .cell))], []),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([], [(3641733, 1059031830, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], []),
  ([(1, .cols .cell .cell)], [])]

theorem run6_11Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 11 33 11 8 7 133119 0 6 1 64 102399 104447 [(0, 5), (0, 6), (0, 7), (1,
  7), (1, 8), (1, 9), (1, 10), (1, 11)] [(11, 1)] run6_11Hard run6_11Cuts 6 16 = true := by decide +kernel

theorem run6_11Table : hardAll true 70 0 run6_11Hard = true := by decide +kernel

theorem run6_11Codes : codes true 70 0 run6_11Cuts = true := by decide +kernel

def run6_12Hard : List Nat := []

def run6_12Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.rows (.cols .cell .cell) (.cols .cell .cell)) .cell) .cell) (.cols (.cols .cell .cell) .cell)) (.cols .cell
  .cell))], [(105284, 3195337684, 0), (105562, 3197809088, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.rows (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) (.cols .cell (.cols (.cols (.cols .cell .cell)
  .cell) .cell)))) (.rows .cell (.cols .cell .cell))) (.cols .cell .cell)) (.cols .cell .cell)) (.cols (.cols (.cols (.rows .cell (.cols (.cols .cell
  (.cols .cell (.cols .cell .cell))) .cell)) .cell) .cell) (.cols .cell .cell)))], [(366715, 3176736226, 0), (498077, 3184430132, 0), (498290,
  3189187158, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.rows (.cols (.cols (.cols (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell .gone) (.cols
  .cell .cell)))) (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell (.cols .cell .cell)))) (.cols (.cols .cell .cell) .cell)) (.cols
  .cell .cell)) (.cols (.cols .cell (.cols (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))) (.cols .cell (.cols .cell (.cols .cell
  .cell))))) (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell .cell))) (.cols (.cols (.cols (.cols .gone .cell) (.cols
  .cell .cell)) (.cols .cell .cell)) (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols .cell .cell))))) (.rows (.cols (.cols .cell .cell) (.cols
  .cell .cell)) (.cols (.cols .cell .cell) (.cols .cell .cell)))) (.cols (.rows .cell (.cols .cell .cell)) (.rows .cell (.cols .cell .cell)))) (.cols
  (.cols (.rows .cell .cell) (.rows (.cols (.cols .cell .cell) .cell) .cell)) .cell)) (.cols .cell (.cols .cell .cell)))], [(628746, 967970475, 0),
  (628748, 3098670111, 0), (628760, 3140258756, 0), (628761, 3141171100, 0), (628860, 3166971095, 0), (759878, 989473977, 0), (759885, 970628911, 0),
  (759887, 3072105417, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.rows (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) .cell) (.rows (.cols (.cols (.cols .cell (.cols
  (.cols (.cols .cell (.cols .gone .cell)) (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell .cell) .cell))) (.cols (.cols .cell .cell) .cell))
  (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell (.cols (.cols (.cols .cell (.cols
  .cell .gone)) (.cols (.cols .cell .cell) (.cols .cell .cell))) (.cols (.cols (.cols .cell .cell) .cell) .cell))) (.cols (.cols .cell .cell) (.cols
  .cell .cell)))))) (.cols (.rows (.cols .cell .cell) (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell)) (.rows .cell .cell))) (.cols
  (.cols (.rows (.cols .cell .cell) .cell) .cell) (.cols .cell (.cols .cell .cell)))) (.cols (.cols (.cols .cell (.cols .cell (.rows .cell .cell)))
  .cell) .cell))], [(891008, 997157333, 0), (891025, 931312717, 0), (1022137, 1001384664, 0), (1022162, 3054593796, 0), (1022164, 3118635402, 0),
  (1022165, 3123293151, 0)])]

theorem run6_12Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 9 33 11 8 7 133119 0 6 1 64 104447 106495 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9)] [(11, 1)] run6_12Hard run6_12Cuts 0 4 = true := by decide +kernel

theorem run6_12Table : hardAll true 70 0 run6_12Hard = true := by decide +kernel

theorem run6_12Codes : codes true 70 0 run6_12Cuts = true := by decide +kernel

def run6_13Hard : List Nat := []

def run6_13Cuts : Marks := [([(1, .cols (.cols (.cols (.cols .cell (.rows (.cols .cell (.cols (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell) .cell)) .cell))
  (.cols (.cols (.rows (.cols (.cols (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)) (.cols (.cols (.cols .cell (.cols .cell .gone))
  (.cols (.cols .cell .cell) .cell)) (.cols .cell (.cols .cell .cell)))) (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols .cell .cell)) (.rows
  (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols (.cols (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols (.cols (.cols
  (.cols .cell .gone) (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell)) (.cols .cell (.cols .cell .cell)))) (.cols (.cols (.cols .cell .cell)
  .cell) .cell)))) (.cols (.rows .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)) .cell))) (.cols (.cols .cell .cell) .cell)) (.cols (.cols
  .cell .cell) .cell))], [(1153155, 1023102109, 0), (1153297, 958978388, 0), (1153298, 3093703080, 0), (1153495, 3174011900, 0), (1284432, 950757134,
  0), (1284433, 3104678104, 0), (1284438, 3131035652, 0)]),
  ([(1, .cols (.cols (.cols .cell (.cols (.cols (.rows .cell .cell) (.rows (.cols .cell .cell) .cell)) (.cols (.rows (.cols (.cols (.cols (.cols .cell
  .cell) (.cols .cell (.cols (.cols .cell .cell) (.cols .cell .gone)))) (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell)
  .cell)) (.cols .cell .cell))) (.cols .cell .cell)) (.cols .cell (.cols .cell .cell))) (.rows (.cols .cell .cell) (.cols (.cols (.cols .cell (.cols
  (.cols .cell (.cols .cell .gone)) (.cols (.cols .cell .cell) (.cols .cell .cell)))) (.cols (.cols .cell .cell) (.cols .cell .cell))) (.cols .cell
  (.cols (.cols (.cols .cell .cell) .cell) .cell))))))) (.cols (.cols (.cols (.rows .cell (.cols (.cols .cell .cell) .cell)) .cell) (.cols .cell
  (.rows (.cols (.cols .cell .cell) .cell) .cell))) (.cols (.cols (.rows .cell .cell) .cell) .cell))) (.cols (.cols .cell .cell) (.cols .cell
  .cell)))], [(1415481, 1016529251, 0), (1415514, 1010358497, 0), (1415566, 3080013386, 0), (1415889, 3180434956, 0), (1546670, 1003173742, 0),
  (1546698, 951626635, 0), (1546705, 3132949868, 0), (1546759, 3159976771, 0), (1547072, 3181990190, 0), (1547177, 3185159266, 0), (1547282,
  3188011011, 0)])]

theorem run6_13Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 9 33 11 8 7 133119 0 6 1 64 104447 106495 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9)] [(11, 1)] run6_13Hard run6_13Cuts 4 6 = true := by decide +kernel

theorem run6_13Table : hardAll true 70 0 run6_13Hard = true := by decide +kernel

theorem run6_13Codes : codes true 70 0 run6_13Cuts = true := by decide +kernel

def run6_14Hard : List Nat := []

def run6_14Cuts : Marks := [([(1, .cols (.cols (.cols (.cols .cell .cell) (.cols .cell (.cols (.rows .cell .cell) (.rows (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols
  .cell .cell))))) (.cols (.cols (.cols (.rows (.cols (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .gone))) (.cols (.cols (.cols .cell .cell)
  (.cols .cell .cell)) (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell)) (.cols .cell (.cols .cell (.cols .cell (.cols
  .cell (.cols (.cols .cell .cell) .cell)))))) (.rows (.cols .cell .cell) (.cols (.cols (.cols (.cols (.cols (.cols .cell .gone) (.cols .cell .cell))
  (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell))) (.cols .cell (.cols .cell .cell))) (.cols (.cols
  .cell .cell) .cell)))) (.cols (.rows (.cols .cell .cell) (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell))) (.rows (.cols .cell .cell)
  (.cols .cell (.cols .cell .cell))))) (.cols (.cols (.rows .cell .cell) (.rows .cell (.cols .cell (.cols (.cols .cell .cell) .cell)))) .cell)))
  (.cols (.cols (.cols .cell .cell) .cell) .cell))], [(1677745, 1016601574, 0), (1677830, 3086770305, 0), (1677831, 3112358083, 0), (1808746,
  1027604879, 0), (1808861, 1018340616, 0), (1808927, 1005603708, 0), (1808932, 1003243407, 0), (1808960, 949473831, 0), (1808961, 3105558591, 0),
  (1809426, 3184878409, 0)]),
  ([(1, .cols (.cols (.cols .cell (.cols .cell (.cols (.rows .cell .cell) .cell))) (.cols (.cols (.cols (.rows .cell .cell) (.rows (.cols (.cols .cell
  .cell) (.cols .cell (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols .cell .gone)) (.cols (.cols .cell .cell) (.cols .cell .cell)))))) (.cols
  .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)))) (.cols (.rows (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell)
  .cell) (.cols .cell .cell)) (.cols (.cols .cell (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell)) (.cols (.cols .cell (.cols .cell
  .cell)) (.cols (.cols (.cols .cell (.cols .cell .gone)) (.cols (.cols .cell .cell) .cell)) (.cols (.cols (.cols .cell .cell) .cell) .cell)))))
  (.rows (.cols .cell (.cols .cell .cell)) (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell .cell))))) (.cols (.cols (.rows .cell
  (.cols .cell .cell)) .cell) (.cols .cell (.rows (.cols .cell .cell) .cell))))) (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols .cell
  (.cols (.cols (.rows .cell .cell) .cell) .cell))))], [(1939907, 1025807848, 0), (1940062, 1003058271, 0), (1940089, 960516492, 0), (1940090,
  3088983258, 0), (1940091, 3112678391, 0), (1940120, 3151680261, 0), (1941104, 3194862207, 0), (2071218, 951523806, 0), (2071219, 3104649411, 0),
  (2071220, 3116038457, 0), (2071699, 3185446168, 0), (2071735, 3186555510, 0)])]

theorem run6_14Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 9 33 11 8 7 133119 0 6 1 64 104447 106495 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (1, 9)] [(11, 1)] run6_14Hard run6_14Cuts 6 8 = true := by decide +kernel

theorem run6_14Table : hardAll true 70 0 run6_14Hard = true := by decide +kernel

theorem run6_14Codes : codes true 70 0 run6_14Cuts = true := by decide +kernel

def run6_15Hard : List Nat := []

def run6_15Cuts : Marks := [([(1, .cols (.cols .cell (.cols (.cols (.cols .cell (.rows .cell .cell)) (.cols (.rows .cell .cell) (.rows (.cols .cell (.cols (.cols .cell (.cols
  (.cols .cell (.cols .cell .gone)) (.cols (.cols .cell .cell) .cell))) (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols .cell (.cols
  .cell .cell))))) (.cols .cell .cell)))) (.cols (.cols (.rows (.cols (.cols .cell .cell) (.cols .cell (.cols (.cols .cell (.cols .cell .cell))
  .cell))) (.cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))) (.cols (.cols (.cols (.cols .cell (.cols .gone .cell)) (.cols .cell
  .cell)) (.cols .cell .cell)) (.cols .cell (.cols .cell .cell))))) (.rows .cell (.cols (.cols .cell .cell) .cell))) (.cols (.rows (.cols .cell .cell)
  (.cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell)))) (.rows .cell (.cols (.cols .cell .cell) .cell)))))) (.cols (.cols (.cols (.cols .cell
  (.rows (.cols .cell .cell) .cell)) (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell .cell)))], [(2202283, 1013294481, 0), (2202333, 993946103,
  0), (2202342, 980178257, 0), (2202345, 963944188, 0), (2202346, 925912541, 0), (2202353, 3133871182, 0), (2202757, 3183354504, 0), (2333471,
  970258291, 0), (2333473, 3089888252, 0), (2333475, 3120561287, 0), (2333478, 3130520110, 0), (2333651, 3173265320, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell (.cols .cell (.rows .cell .cell))) .cell) (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols (.rows .cell
  (.cols (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell) .cell) .cell)) (.rows (.cols (.cols (.cols (.cols .cell .cell) .cell)
  (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell .cell))) (.cols (.cols (.cols .gone .cell) .cell) .cell))) (.cols (.cols
  (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols .cell (.cols .cell .cell))) .cell)) (.cols (.cols (.cols .cell .cell) .cell) .cell))) (.cols
  (.rows (.cols (.cols .cell .cell) .cell) (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell (.cols (.cols .cell .gone) (.cols .cell .cell))))
  (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell))) (.cols (.cols (.cols .cell .cell) .cell)
  .cell))) (.rows .cell (.cols (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)) .cell)))))) (.cols (.cols (.cols (.cols (.rows .cell
  (.cols .cell .cell)) (.rows .cell .cell)) (.cols .cell (.rows .cell (.cols .cell .cell)))) .cell) (.cols .cell .cell)))], [(2463753, 1044184411, 0),
  (2464211, 1034938746, 0), (2464596, 975201623, 0), (2464599, 3095441394, 0), (2595710, 994811338, 0), (2595723, 960305363, 0), (2595724, 3090959231,
  0), (2595757, 3153415551, 0)])]

theorem run6_15Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 9 33 11 8 7 133119 0 6 1 64 104447 106495 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (1, 9)] [(11, 1)] run6_15Hard run6_15Cuts 8 10 = true := by decide +kernel

theorem run6_15Table : hardAll true 70 0 run6_15Hard = true := by decide +kernel

theorem run6_15Codes : codes true 70 0 run6_15Cuts = true := by decide +kernel

def run6_16Hard : List Nat := []

def run6_16Cuts : Marks := [([(1, .cols (.cols (.cols .cell .cell) (.cols (.cols (.cols .cell (.rows .cell .cell)) .cell) (.cols (.cols .cell (.rows .cell .cell)) (.cols (.rows
  (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))) .cell) (.rows (.cols (.cols (.cols (.cols (.cols (.cols .cell .gone) (.cols .cell
  .cell)) (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell)) (.cols (.cols .cell .cell) (.cols .cell .cell))) (.cols .cell .cell)) (.cols .cell
  (.cols (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell) (.cols (.cols .cell (.cols .gone (.cols .cell .cell))) (.cols (.cols .cell
  .cell) (.cols .cell (.cols .cell .cell))))))))))) (.cols (.cols (.cols (.cols (.rows (.cols .cell .cell) (.cols (.cols (.cols .cell (.cols .cell
  .cell)) (.cols .cell .cell)) (.cols .cell .cell))) (.rows .cell (.cols .cell .cell))) (.cols .cell .cell)) (.cols .cell .cell)) (.cols (.cols (.cols
  .cell (.rows .cell (.cols .cell .cell))) (.cols .cell .cell)) .cell)))], [(2726848, 929715756, 0), (2726852, 3127468646, 0), (2857887, 1016897513,
  0), (2857968, 978451442, 0), (2857970, 968239545, 0), (2857971, 956104229, 0), (2857972, 3101602533, 0), (2857975, 3125690104, 0)]),
  ([(1, .cols (.cols .cell (.cols (.cols .cell .cell) (.cols (.cols .cell (.rows (.cols .cell .cell) .cell)) (.cols .cell (.rows (.cols .cell (.cols
  .cell (.cols .cell .cell))) .cell))))) (.cols (.cols (.cols (.cols (.rows (.cols .cell (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .gone)))
  (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols (.cols (.cols .cell .cell) .cell) .cell))) (.cols (.cols .cell .cell) .cell)) (.rows (.cols
  (.cols .cell .cell) .cell) (.cols (.cols .cell (.cols .cell (.cols (.cols (.cols .cell .gone) (.cols .cell .cell)) (.cols (.cols .cell .cell)
  .cell)))) (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) .cell)))) (.cols (.rows .cell (.cols (.cols .cell .cell) .cell)) .cell)) (.cols
  (.cols .cell .cell) .cell)) (.cols (.cols .cell .cell) (.cols .cell .cell))))], [(2989094, 945647876, 0), (2989098, 3126909936, 0), (3120215,
  965579919, 0), (3120216, 942587129, 0), (3120420, 3175088826, 0), (3120530, 3180618251, 0)])]

theorem run6_16Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 9 33 11 8 7 133119 0 6 1 64 104447 106495 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (1, 9)] [(11, 1)] run6_16Hard run6_16Cuts 10 12 = true := by decide +kernel

theorem run6_16Table : hardAll true 70 0 run6_16Hard = true := by decide +kernel

theorem run6_16Codes : codes true 70 0 run6_16Cuts = true := by decide +kernel

def run6_17Hard : List Nat := []

def run6_17Cuts : Marks := [([(1, .cols (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))) (.cols (.cols (.cols (.cols (.rows .cell .cell) (.rows (.cols .cell .cell)
  .cell)) (.cols (.rows (.cols (.cols (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols .gone .cell)) (.cols (.cols .cell .cell) .cell))) (.cols
  (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols .cell .cell))) (.cols .cell (.cols .cell
  (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell (.cols .cell .gone)) (.cols (.cols .cell .cell) (.cols .cell .cell)))))))
  (.rows (.cols .cell .cell) (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) .cell)) .cell) (.cols (.cols
  .cell .cell) .cell)) (.cols (.cols (.cols .cell .cell) .cell) .cell))))) (.cols (.cols (.rows .cell (.cols .cell .cell)) (.rows .cell (.cols .cell
  (.cols .cell .cell)))) (.cols (.rows .cell .cell) .cell))) (.cols .cell .cell)))], [(3251270, 1014791520, 0), (3251326, 992685983, 0), (3251331,
  985679667, 0), (3251337, 952209248, 0), (3251338, 3104801976, 0), (3251339, 3116362412, 0), (3251341, 3126337744, 0), (3251343, 3131582530, 0),
  (3251477, 3171134010, 0), (3382454, 980140203, 0), (3382456, 971404345, 0), (3382458, 3081377275, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell (.cols (.cols (.rows (.cols .cell .cell) .cell) .cell) (.cols (.rows .cell .cell) (.rows .cell .cell))))) (.cols
  (.cols (.cols .cell (.cols (.rows (.cols .cell (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell) .cell)) .cell) (.rows (.cols
  (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell (.cols (.cols .cell (.cols .cell .gone)) (.cols (.cols .cell .cell) (.cols .cell .cell))))
  (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell))) .cell))) (.cols (.cols (.rows (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols
  (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols (.cols .cell .cell) (.cols .gone .cell)) (.cols .cell .cell)))) (.cols (.cols
  (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) .cell)))) (.rows (.cols (.cols .cell .cell) .cell) (.cols (.cols (.cols (.cols .cell .cell)
  .cell) .cell) (.cols .cell .cell)))) (.cols .cell .cell))) (.cols (.cols (.cols (.rows (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) .cell)
  (.cols .cell .cell)) (.cols .cell (.cols .cell .cell)))))], [(3513578, 3095640583, 0), (3513594, 3145082444, 0), (3513618, 3155717333, 0), (3513627,
  3157953534, 0), (3513805, 3176690302, 0), (3644630, 1014823332, 0), (3644693, 980067342, 0), (3644695, 971154761, 0), (3644697, 3087020262, 0),
  (3644702, 3130766858, 0)])]

theorem run6_17Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 9 33 11 8 7 133119 0 6 1 64 104447 106495 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (1, 9)] [(11, 1)] run6_17Hard run6_17Cuts 12 14 = true := by decide +kernel

theorem run6_17Table : hardAll true 70 0 run6_17Hard = true := by decide +kernel

theorem run6_17Codes : codes true 70 0 run6_17Cuts = true := by decide +kernel

def run6_18Hard : List Nat := [4169167]

def run6_18Cuts : Marks := [([(1, .cols (.cols .cell (.cols .cell (.cols (.cols (.rows (.cols .cell (.cols (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell) .cell))
  .cell) .cell) (.cols (.rows .cell .cell) .cell)))) (.cols (.cols (.cols .cell (.cols (.rows .cell .cell) (.rows .cell .cell))) (.cols (.cols (.rows
  .cell .cell) (.rows (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols (.cols .gone .cell) (.cols .cell .cell)) (.cols .cell
  .cell))) (.cols (.cols .cell .cell) .cell)) (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols .cell (.cols (.cols .cell (.cols .cell (.cols
  .cell .cell))) (.cols (.cols .cell (.cols .cell (.cols .gone .cell))) (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell
  .cell))))))) (.cols (.rows (.cols (.cols (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))) .cell) (.cols .cell .cell)) (.cols (.cols
  (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols .cell .cell)) (.cols .cell .cell))) (.rows (.cols .cell .cell) (.cols (.cols (.cols (.cols
  .cell .cell) .cell) .cell) .cell))))) (.cols (.cols (.cols .cell .cell) (.cols (.rows .cell (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell)
  .cell) .cell) .cell)) .cell)) (.cols .cell .cell))))], [(3774826, 1046706866, 0), (3775795, 999995169, 0), (3775803, 993777103, 0), (3775815,
  950671865, 0), (3775816, 3105778445, 0), (3776313, 3186675080, 0), (3906054, 1045136867, 0), (3906876, 1012519014, 0), (3906933, 943182004, 0)]),
  ([(1, .cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell)) (.cols (.cols (.cols .cell (.cols .cell (.rows
  .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)))) (.cols (.cols (.rows .cell .cell) (.rows .cell .cell)) (.cols (.rows (.cols .cell (.cols
  (.cols (.cols (.cols .cell (.cols .cell .gone)) (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell))) .cell)
  (.rows (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell (.cols .cell .cell)) .cell)) (.cols (.cols (.cols .cell (.cols .cell (.cols
  .cell (.cols .cell .cell)))) (.cols (.cols (.cols (.cols .gone .cell) (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell .cell))) (.cols (.cols
  (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell))))))) (.cols (.cols (.cols
  (.rows (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols .cell .cell)) .cell) .cell) (.cols .cell .cell))))], [(4037992, 1012866753, 0),
  (4038022, 1004092367, 0), (4038027, 1001587963, 0), (4038050, 952371749, 0), (4038061, 3139592447, 0), (4169168, 3111500279, 0), (4169170,
  3124254210, 0)])]

theorem run6_18Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 9 33 11 8 7 133119 0 6 1 64 104447 106495 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (1, 9)] [(11, 1)] run6_18Hard run6_18Cuts 14 16 = true := by decide +kernel

theorem run6_18Table : hardAll true 70 0 run6_18Hard = true := by decide +kernel

theorem run6_18Codes : codes true 70 0 run6_18Cuts = true := by decide +kernel

end AsIf.Digamma
