import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run10. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run10_10Hard : List Nat := []

def run10_10Cuts : Marks := [([(1, .cols (.cols (.cols .cell .cell) (.cols .cell (.cols .cell (.rows .cell .cell)))) (.cols (.cols .cell (.cols .cell (.rows .cell .cell))) (.cols
  (.cols (.rows (.cols (.rows .cell .cell) (.rows .cell .cell)) .cell) (.rows (.cols (.rows (.cols (.rows (.rows (.rows .cell .cell) .cell) .cell)
  (.rows .cell (.rows .cell (.rows .cell .cell)))) (.cols (.rows (.rows (.rows .cell .cell) .cell) .cell) (.rows (.rows (.rows .cell .cell) .cell)
  .cell))) (.rows (.cols .cell .cell) (.cols (.rows (.rows .cell .cell) (.rows .cell (.rows .cell .cell))) .cell))) (.cols (.rows (.cols (.rows (.rows
  (.rows .cell .cell) .cell) .cell) (.rows .cell .cell)) .cell) (.rows (.cols (.rows (.rows (.rows .cell .cell) .cell) .cell) (.rows .cell (.rows
  .cell (.rows .cell .cell)))) (.cols (.rows .cell .cell) (.rows (.rows (.rows .cell .cell) .cell) .cell)))))) (.cols (.rows (.cols (.rows (.cols
  .cell (.rows .cell .cell)) (.cols (.rows .cell .cell) .cell)) .cell) (.cols (.rows (.cols .cell .cell) (.cols (.rows .cell (.rows .cell .cell))
  (.rows .cell (.rows .cell (.rows .cell .cell))))) .cell)) (.rows (.cols .cell (.rows .cell (.cols .cell .cell))) (.cols .cell .cell))))))],
  [(654261, 3115909887, 0), (662453, 974176737, 0), (719797, 1004598182, 0), (719798, 3115464534, 0), (727990, 974287634, 0), (785335, 3117220800,
  0)]),
  ([(1, .cols .cell (.cols (.cols .cell (.cols .cell (.rows (.cols .cell .cell) (.cols .cell .cell)))) (.cols (.cols .cell (.rows (.cols .cell (.cols
  (.rows .cell .cell) (.rows (.rows .cell .cell) .cell))) .cell)) (.cols (.cols (.rows (.cols (.rows (.rows (.rows (.rows .cell .cell) (.rows .cell
  .cell)) .cell) (.rows .cell .cell)) (.rows (.rows .cell (.rows .cell .cell)) (.rows (.rows (.rows .cell .cell) .cell) .cell))) (.cols (.rows .cell
  .cell) (.rows .cell .cell))) (.rows (.cols (.rows .cell (.rows .cell .cell)) .cell) (.cols (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell)
  (.rows .cell .cell)) (.rows .cell (.rows (.rows (.rows .gone .cell) .cell) .cell))))) (.cols (.rows (.cols .cell .cell) (.cols (.rows .cell .cell)
  .cell)) (.rows .cell .cell))))))], [(850872, 3120858365, 0), (965562, 3140423099, 0), (981946, 3128011445, 0), (990138, 3091929132, 0)]),
  ([(1, .cols (.cols .cell .cell) (.cols .cell (.cols .cell (.cols (.cols (.rows (.cols .cell (.rows .cell (.rows .cell .cell))) .cell) (.rows (.cols
  (.rows .cell .cell) (.rows (.rows .cell .cell) .cell)) (.cols .cell (.rows .cell .cell)))) (.cols (.rows (.cols (.rows (.rows (.rows (.rows .cell
  .cell) .cell) (.rows .cell .cell)) (.rows .cell .cell)) (.rows (.rows .cell (.rows (.rows .cell .cell) .cell)) (.rows (.rows (.rows .cell .cell)
  (.rows .cell .cell)) (.rows .cell .cell)))) (.cols (.rows .cell .cell) (.rows (.rows .cell .cell) .cell))) (.rows (.cols (.rows .cell .cell) .cell)
  (.cols (.rows (.rows (.rows (.rows .cell .cell) (.rows .cell .cell)) (.rows .cell .cell)) (.rows (.rows .cell .cell) .cell)) (.rows .cell (.rows
  (.rows (.rows .cell .cell) (.rows .gone .cell)) (.rows .cell .cell))))))))))], [(1055675, 3115983765, 0), (1088443, 994811925, 0), (1129401,
  1018411600, 0), (1145788, 989034815, 0), (1268670, 947919949, 0), (1284993, 1054464321, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols (.cols (.cols (.rows (.cols (.rows .cell .cell) .cell) .cell) .cell) .cell) (.cols (.cols .cell (.rows .cell
  .cell)) (.cols (.rows (.cols .cell .cell) .cell) (.rows (.cols (.rows .cell .cell) (.rows (.rows (.rows .cell .cell) .cell) .cell)) (.cols .cell
  (.rows .cell .cell))))))))], [])]

theorem run10_10Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 5 33 10 6 7 254207 0 10 5 1024 7039 7103 [(0, 0), (1, 0), (2, 0), (3,
  0), (3, 1), (4, 0), (4, 1), (4, 2), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5)] [(6, 1)] run10_10Hard run10_10Cuts 2 6 = true := by decide +kernel

theorem run10_10Table : hardAll true 74 0 run10_10Hard = true := by decide +kernel

theorem run10_10Codes : codes true 74 0 run10_10Cuts = true := by decide +kernel

def run10_11Hard : List Nat := []

def run10_11Cuts : Marks := [([(1, .cols .cell (.cols .cell (.cols (.cols (.cols (.rows .cell .cell) .cell) .cell) (.cols (.cols .cell (.rows .cell (.cols .cell (.rows .cell
  .cell)))) (.cols .cell (.rows .cell .cell))))))], [(1604535, 1034832689, 0), (1612732, 1028349576, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols (.cols .cell (.rows .cell .cell)) .cell))))], [(2063285, 1041488813, 0), (2071462, 1048636074,
  0)]),
  ([(1, .cols .cell (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell)))], [(2194311, 1056142128, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols (.rows (.cols .cell (.rows (.rows .cell .cell) .cell)) .cell) .cell)))))], []),
  ([(1, .cols .cell (.cols .cell .cell))], [(2726809, 1053702432, 0)]),
  ([(1, .cols .cell (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols .cell .cell))))], []),
  ([(1, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols .cell (.cols (.cols .cell (.cols .cell (.rows (.cols (.rows .cell .cell) .cell)
  .cell))) .cell)))], [(3365795, 1053253839, 0)]),
  ([(1, .cols .cell .cell)], []),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([(1, .cols .cell .cell)], [(3996558, 1058403403, 0)])]

theorem run10_11Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 5 33 10 6 7 254207 0 10 5 1024 7039 7103 [(2, 0), (3, 0), (4, 0), (4,
  1), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5)] [(6, 1)] run10_11Hard run10_11Cuts 6 16 = true := by decide +kernel

theorem run10_11Table : hardAll true 74 0 run10_11Hard = true := by decide +kernel

theorem run10_11Codes : codes true 74 0 run10_11Cuts = true := by decide +kernel

def run10_12Hard : List Nat := []

def run10_12Cuts : Marks := [([(1, .cols (.cols (.cols .cell (.cols .cell (.rows (.cols .cell (.rows (.cols (.rows .cell .cell) .cell) .cell)) .cell))) .cell) (.cols .cell
  .cell))], [(121804, 3194711535, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols (.rows (.cols (.rows .cell .cell) .cell) .cell) (.rows .cell (.cols .cell (.cols
  .cell .cell)))) (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols .cell (.cols (.cols .cell .cell) .cell))))], []),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell)))) (.cols .cell .cell))], []),
  ([(1, .cols (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell .cell))], [(809953,
  3198155445, 0), (924614, 3183657327, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols (.rows .cell (.cols .cell .cell)) (.rows (.cols (.rows .cell .cell) .cell) .cell)) (.cols (.rows (.cols .cell
  (.rows (.rows .cell (.rows .cell .cell)) .cell)) .cell) .cell)) (.cols .cell .cell)) (.cols (.cols (.cols (.rows .cell (.cols .cell .cell)) .cell)
  .cell) .cell)) (.cols (.cols (.cols (.cols (.rows (.cols .cell .cell) .cell) .cell) .cell) .cell) .cell))], [(1276891, 3193815758, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols (.rows (.cols (.rows (.rows (.rows .cell (.rows .cell .cell)) (.rows (.rows .cell .cell) .cell)) (.rows .cell
  .cell)) (.rows .cell (.rows (.rows (.rows .cell .cell) .cell) (.rows (.rows .cell .cell) .cell)))) (.cols (.rows .cell .cell) (.rows (.rows .cell
  .cell) .cell))) (.rows (.cols (.rows (.rows (.rows .cell .cell) .cell) .cell) .cell) (.cols (.rows (.rows (.rows .cell .cell) (.rows (.rows .cell
  .cell) (.rows .cell .cell))) (.rows .cell .cell)) (.rows .cell (.rows .cell (.rows (.rows .cell .gone) (.rows .cell .cell))))))) (.cols (.rows
  (.cols .cell .cell) (.cols .cell .cell)) .cell)) (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell)) (.cols (.cols .cell (.cols .cell .cell))
  .cell))], [(1366977, 3158403792, 0), (1432512, 991044561, 0), (1481665, 3103818399, 0), (1555394, 3089356382, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) (.rows (.cols (.rows .cell .cell) (.rows (.rows (.rows .cell
  .cell) .cell) (.rows (.rows .cell .cell) .cell))) .cell)) (.cols (.rows (.cols (.rows (.rows .cell (.rows .cell (.rows .gone .cell))) (.rows (.rows
  .cell .cell) (.rows .cell .cell))) (.rows .cell (.rows .cell (.rows .cell (.rows .cell .gone))))) (.cols (.rows (.rows .cell .cell) .cell) (.rows
  (.rows (.rows (.rows .cell .cell) .cell) .cell) .cell))) (.rows (.cols .cell (.rows .cell .cell)) (.cols (.rows (.rows (.rows .cell .cell) .cell)
  (.rows (.rows (.rows .cell .cell) .cell) (.rows .cell .cell))) (.rows .cell (.rows .cell .cell)))))) (.cols (.cols (.rows .cell (.cols .cell .cell))
  .cell) .cell)) (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell))], [(1629123, 3083018588, 0), (1702852, 3097231207, 0), (1735620, 995065615,
  0), (1735621, 3146418160, 0), (1776581, 3108568650, 0)])]

theorem run10_12Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 4 33 10 6 7 254207 0 10 5 1024 7103 7167 [(0, 0), (1, 0), (2, 0), (3,
  0), (3, 1), (4, 0), (4, 1), (4, 2), (5, 1), (5, 2), (5, 3), (5, 4)] [(6, 1)] run10_12Hard run10_12Cuts 0 7 = true := by decide +kernel

theorem run10_12Table : hardAll true 74 0 run10_12Hard = true := by decide +kernel

theorem run10_12Codes : codes true 74 0 run10_12Cuts = true := by decide +kernel

def run10_13Hard : List Nat := []

def run10_13Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.cols (.rows (.cols .cell .cell) (.cols (.rows .cell .cell) .cell)) (.rows .cell (.cols .cell (.rows .cell
  .cell)))) (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) (.rows (.cols (.rows (.rows .cell .cell) .cell) (.rows (.rows (.rows (.rows .cell
  .cell) (.rows .cell .cell)) (.rows (.rows .cell .cell) .cell)) (.rows .cell .cell))) (.cols .cell (.rows (.rows .cell .cell) .cell))))) (.cols
  (.cols (.rows (.cols (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell) (.rows (.rows .cell (.rows .cell .cell)) (.rows (.rows .cell .cell)
  .cell))) (.rows .cell (.rows (.rows .cell .cell) .cell))) (.cols (.rows (.rows (.rows .cell .cell) .cell) .cell) (.rows (.rows (.rows .cell (.rows
  .cell .cell)) (.rows (.rows .cell .cell) .cell)) (.rows (.rows .cell .cell) .cell)))) (.rows .cell (.cols (.rows .cell (.rows .cell (.rows .cell
  (.rows .cell .cell)))) .cell))) (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols .cell .cell))) (.cols (.cols .cell (.cols .cell (.cols .cell
  .cell))) (.cols .cell .cell)))], [(1891270, 996999594, 0), (1973191, 998727237, 0), (2038720, 1031691560, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols .cell (.rows .cell .cell)) (.cols (.rows (.cols .cell .cell) .cell) (.rows (.cols (.rows (.rows .cell .cell)
  .cell) .cell) (.cols .cell .cell)))) (.cols (.cols (.rows (.cols (.rows .cell .cell) (.rows .cell .cell)) .cell) (.rows (.cols (.rows (.rows (.rows
  .cell .cell) .cell) (.rows .cell .cell)) (.rows (.rows (.rows .cell .cell) (.rows .cell (.rows .cell .cell))) (.rows (.rows (.rows .cell .cell)
  (.rows .cell .cell)) (.rows .cell .cell)))) (.cols (.rows .cell .cell) (.rows (.rows (.rows .cell (.rows .cell .cell)) .cell) .cell)))) (.cols
  (.rows (.cols (.rows .cell (.rows .cell .cell)) .cell) (.cols (.rows (.rows (.rows (.rows .cell .gone) (.rows .cell .cell)) (.rows (.rows .cell
  .cell) (.rows .cell .cell))) (.rows (.rows .cell .cell) (.rows (.rows .cell .cell) .cell))) (.rows .cell (.rows (.rows (.rows .cell .cell) (.rows
  .cell .cell)) (.rows (.rows .cell .cell) .cell))))) (.rows .cell (.cols .cell .cell))))) (.cols (.cols (.cols (.rows .cell (.cols .cell .cell))
  .cell) .cell) (.cols (.cols .cell .cell) .cell))) (.cols (.cols .cell .cell) .cell))], [(2186181, 1025570128, 0), (2243531, 948896332, 0), (2300872,
  1021569038, 0), (2325467, 3186142210, 0), (2333638, 1027297727, 0)])]

theorem run10_13Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 4 33 10 6 7 254207 0 10 5 1024 7103 7167 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (4, 1), (5, 1), (5, 2), (5, 3), (5, 4)] [(6, 1)] run10_13Hard run10_13Cuts 7 9 = true := by decide +kernel

theorem run10_13Table : hardAll true 74 0 run10_13Hard = true := by decide +kernel

theorem run10_13Codes : codes true 74 0 run10_13Cuts = true := by decide +kernel

def run10_14Hard : List Nat := []

def run10_14Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols (.rows (.cols (.rows .cell .cell) .cell) .cell) (.rows .cell
  .cell))) (.cols (.cols (.rows (.cols (.rows .cell .cell) .cell) .cell) (.rows .cell (.cols (.rows .cell .cell) .cell))) (.cols (.rows (.cols (.rows
  (.rows .cell .cell) .cell) (.rows (.rows (.rows (.rows .cell .cell) .cell) (.rows .cell .cell)) .cell)) (.cols .cell (.rows (.rows .cell .cell)
  .cell))) (.rows (.cols (.rows (.rows (.rows (.rows .cell .cell) .cell) (.rows (.rows .cell .cell) (.rows .cell .cell))) (.rows (.rows (.rows .cell
  .cell) .cell) .cell)) (.rows .cell (.rows .cell (.rows .cell (.rows .cell .cell))))) (.cols (.rows (.rows .cell .cell) (.rows (.rows .cell .cell)
  .cell)) (.rows (.rows (.rows (.rows .cell .cell) (.rows .cell .cell)) .cell) .cell)))))) (.cols (.cols (.cols (.rows (.cols (.rows .cell (.rows
  .cell .cell)) .cell) (.cols (.rows (.rows .cell (.rows .cell (.rows .cell .cell))) (.rows (.rows (.rows .cell .cell) .cell) (.rows .cell .cell)))
  .cell)) (.rows (.cols (.rows (.rows .cell (.rows (.rows .cell .cell) .cell)) (.rows .cell .cell)) .cell) (.cols (.rows .cell (.rows (.rows (.rows
  .cell .cell) .cell) .cell)) .cell))) (.cols (.rows .cell (.cols (.rows .cell .cell) .cell)) .cell)) (.cols (.cols (.rows .cell (.cols (.rows .cell
  (.rows .cell .cell)) .cell)) .cell) .cell))) (.cols (.cols (.cols .cell .cell) .cell) .cell))], [(2399181, 3117064840, 0), (2407373, 969093633, 0),
  (2481102, 3115302192, 0), (2546670, 3195512887, 0), (2595792, 3147872218, 0), (2603983, 995974927, 0), (2612177, 3157502070, 0), (2612217,
  3198553378, 0)]),
  ([(1, .cols (.cols (.cols .cell (.cols (.cols (.rows (.cols (.rows (.rows .cell .cell) .cell) .cell) (.cols .cell .cell)) (.rows .cell .cell)) (.cols
  (.rows .cell (.cols .cell .cell)) (.rows .cell .cell)))) (.cols (.cols (.cols (.rows (.cols (.rows (.rows (.rows .cell .cell) .cell) .cell) (.rows
  (.rows (.rows .cell (.rows .cell .cell)) (.rows .cell .cell)) (.rows .cell .cell))) (.cols .cell (.rows .cell .cell))) (.rows (.cols (.rows .cell
  (.rows .cell (.rows (.rows .cell .cell) (.rows .cell .cell)))) .cell) (.cols (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell) .cell) (.rows
  (.rows (.rows .cell .cell) (.rows .cell (.rows .cell .gone))) (.rows (.rows (.rows .cell .cell) .cell) (.rows .cell .cell)))))) (.cols (.rows (.cols
  (.rows .cell (.rows .cell (.rows .cell .cell))) .cell) (.cols (.rows .cell (.rows .cell (.rows .cell (.rows .cell .cell)))) .cell)) (.rows .cell
  .cell))) (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols .cell .cell)) .cell)))], [(2644942, 1013942263, 0), (2661337,
  3179939615, 0), (2694095, 1010634188, 0), (2702275, 1037060654, 0), (2710480, 1001620255, 0), (2784210, 3141912953, 0), (2808786, 3126288307, 0),
  (2816978, 3099448995, 0), (2825170, 975685172, 0)])]

theorem run10_14Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 4 33 10 6 7 254207 0 10 5 1024 7103 7167 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (4, 1), (5, 1), (5, 2), (5, 3), (5, 4)] [(6, 1)] run10_14Hard run10_14Cuts 9 11 = true := by decide +kernel

theorem run10_14Table : hardAll true 74 0 run10_14Hard = true := by decide +kernel

theorem run10_14Codes : codes true 74 0 run10_14Cuts = true := by decide +kernel

def run10_15Hard : List Nat := [3529702]

def run10_15Cuts : Marks := [([(1, .cols (.cols (.cols .cell (.cols .cell (.cols .cell (.rows .cell .cell)))) (.cols (.cols (.cols (.rows (.cols .cell (.rows .cell (.rows .cell
  (.rows .cell .cell)))) .cell) (.rows (.cols (.rows .cell .cell) (.rows .cell (.rows .cell (.rows .cell .cell)))) (.cols (.rows .cell .cell) (.rows
  (.rows .cell .cell) .cell)))) (.cols (.rows (.cols (.rows (.rows (.rows .cell (.rows .cell .cell)) (.rows .cell .cell)) (.rows .cell .cell)) (.rows
  (.rows .cell .cell) (.rows (.rows .cell .cell) (.rows (.rows .gone .cell) (.rows .cell .cell))))) (.cols (.rows .cell .cell) (.rows (.rows (.rows
  .cell .cell) (.rows .cell .cell)) .cell))) (.rows (.cols .cell .cell) (.cols (.rows (.rows .cell (.rows .cell (.rows .cell .cell))) (.rows (.rows
  (.rows .cell .cell) (.rows .cell .cell)) (.rows .cell .cell))) (.rows .cell .cell))))) (.cols (.cols (.rows .cell (.cols .cell .cell)) .cell)
  .cell))) (.cols (.cols (.cols .cell (.cols (.rows (.cols (.rows (.rows .cell .cell) .cell) .cell) .cell) .cell)) .cell) (.cols .cell .cell)))],
  [(2964434, 1012179431, 0), (2989012, 3085803917, 0), (3005401, 3172368971, 0), (3021780, 993692928, 0), (3054554, 3173273265, 0), (3054576,
  3193537519, 0), (3079124, 1006681551, 0), (3111894, 3147027960, 0)]),
  ([(1, .cols (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols (.cols (.rows .cell .cell) (.rows .cell .cell)) (.cols (.rows (.cols .cell (.rows
  .cell (.rows .cell .cell))) (.cols .cell .cell)) (.rows (.cols (.rows (.rows (.rows .cell (.rows .cell .cell)) .cell) (.rows .cell .cell)) (.rows
  (.rows (.rows .cell (.rows .cell .cell)) (.rows .cell .cell)) (.rows .cell .cell))) (.cols (.rows (.rows .cell .cell) .cell) (.rows (.rows .cell
  .cell) (.rows (.rows (.rows .cell .cell) .cell) .cell)))))) (.cols (.cols (.rows (.cols (.rows (.rows .cell .cell) (.rows .cell (.rows (.rows .gone
  .cell) .cell))) (.rows (.rows .cell .cell) .cell)) (.cols (.rows (.rows .cell .cell) (.rows (.rows .cell .cell) .cell)) (.rows (.rows .cell (.rows
  .cell (.rows .cell .gone))) (.rows (.rows (.rows .cell .cell) .cell) .cell)))) (.rows (.cols .cell .cell) (.cols .cell .cell))) (.cols .cell
  .cell)))) (.cols (.cols (.cols .cell (.cols .cell (.rows (.cols .cell (.rows .cell .cell)) .cell))) (.cols .cell (.cols .cell .cell))) (.cols (.cols
  .cell .cell) .cell)))], [(3169238, 972122928, 0), (3169248, 3181156638, 0), (3185622, 989197793, 0), (3193814, 992564507, 0), (3210198, 998438949,
  0), (3234775, 3133604651, 0), (3251159, 3102161746, 0), (3341272, 3091164342, 0), (3357687, 3195560512, 0)]),
  ([(1, .cols (.cols (.cols .cell .cell) (.cols (.cols (.cols .cell (.rows .cell .cell)) (.cols .cell (.rows (.cols (.rows .cell (.rows .cell .cell))
  (.rows .cell .cell)) .cell))) (.cols (.cols (.rows (.cols (.rows (.rows .cell (.rows .cell .cell)) .cell) (.rows .cell .cell)) .cell) (.rows (.cols
  (.rows (.rows (.rows (.rows .cell .cell) (.rows .gone .cell)) (.rows .cell .cell)) (.rows .cell .cell)) (.rows .cell (.rows .cell (.rows (.rows
  .cell .cell) (.rows .cell .cell))))) (.cols (.rows (.rows (.rows .cell .cell) .cell) .cell) (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell)
  (.rows .cell .cell))))) (.cols (.rows (.cols (.rows .cell .cell) .cell) (.cols (.rows (.rows .cell .cell) (.rows (.rows (.rows .cell .cell) .cell)
  (.rows .cell .cell))) (.rows .cell (.rows .cell (.rows .cell .cell))))) (.rows .cell (.cols .cell .cell)))))) (.cols (.cols (.cols (.cols .cell
  .cell) .cell) (.cols .cell .cell)) .cell))], [(3431385, 3093345100, 0), (3521498, 3104550021, 0), (3619803, 969993464, 0)])]

theorem run10_15Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 4 33 10 6 7 254207 0 10 5 1024 7103 7167 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (4, 1), (5, 1), (5, 2), (5, 3), (5, 4)] [(6, 1)] run10_15Hard run10_15Cuts 11 14 = true := by decide +kernel

theorem run10_15Table : hardAll true 74 0 run10_15Hard = true := by decide +kernel

theorem run10_15Codes : codes true 74 0 run10_15Cuts = true := by decide +kernel

def run10_16Hard : List Nat := [3898334]

def run10_16Cuts : Marks := [([(1, .cols (.cols .cell (.cols (.cols .cell .cell) (.cols (.cols (.rows .cell .cell) (.rows (.cols .cell (.rows .cell .cell)) .cell)) (.cols (.rows
  (.cols (.rows (.rows .cell (.rows (.rows .cell .cell) .cell)) .cell) (.rows (.rows (.rows .cell (.rows .cell .cell)) (.rows (.rows .cell .cell)
  .cell)) (.rows .cell .cell))) (.cols .cell (.rows .cell .cell))) (.rows (.cols (.rows .cell (.rows .cell (.rows .cell (.rows .cell .gone)))) (.rows
  .cell (.rows .cell .cell))) (.cols (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell) (.rows (.rows .cell .cell) .cell)) (.rows .cell (.rows
  (.rows .cell (.rows .cell .cell)) (.rows (.rows .cell .cell) .cell))))))))) (.cols (.cols (.cols (.cols (.rows .cell (.cols .cell .cell)) .cell)
  (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell .cell)))], [(3709916, 959792821, 0), (3718108, 979284694, 0), (3800029, 3103762609, 0),
  (3890142, 3120452420, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols (.cols .cell .cell) (.cols (.cols .cell (.rows .cell .cell)) (.cols (.rows
  (.cols .cell (.rows .cell .cell)) .cell) (.rows (.cols (.rows .cell .cell) (.rows (.rows .cell .cell) .cell)) (.cols (.rows .cell .cell) (.rows
  (.rows (.rows .cell .cell) .cell) .cell))))))) (.cols (.cols (.cols (.cols (.rows (.cols (.rows (.rows .cell (.rows (.rows .cell .cell) (.rows .cell
  .cell))) (.rows (.rows (.rows .cell .cell) (.rows .cell .cell)) .cell)) .cell) (.cols (.rows .cell .cell) (.rows (.rows (.rows .cell (.rows .gone
  .cell)) (.rows .cell .cell)) (.rows .cell .cell)))) (.rows (.cols .cell .cell) (.cols (.rows .cell (.rows (.rows .cell .cell) (.rows .cell (.rows
  .gone .cell)))) .cell))) (.cols (.rows .cell (.cols .cell .cell)) (.rows (.cols .cell .cell) .cell))) (.cols .cell (.cols .cell .cell))) (.cols
  .cell .cell)))], [(3980253, 1013868559, 0), (3996639, 970299541, 0), (4086752, 3100733005, 0), (4111328, 989120365, 0), (4135897, 1030542947, 0),
  (4185057, 3082127404, 0)])]

theorem run10_16Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 4 33 10 6 7 254207 0 10 5 1024 7103 7167 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (4, 1), (5, 1), (5, 2), (5, 3), (5, 4)] [(6, 1)] run10_16Hard run10_16Cuts 14 16 = true := by decide +kernel

theorem run10_16Table : hardAll true 74 0 run10_16Hard = true := by decide +kernel

theorem run10_16Codes : codes true 74 0 run10_16Cuts = true := by decide +kernel

def run10_17Hard : List Nat := []

def run10_17Cuts : Marks := [([(3, .cols (.cols (.cols .cell .cell) (.cols (.cols (.cols (.rows .cell (.cols .cell (.rows (.rows .cell .cell) .cell))) .cell) .cell) .cell))
  .cell), (5, .cols (.cols .cell .cell) .cell)], []),
  ([(2, .cols .cell .cell), (4, .cols (.cols .cell .cell) .cell), (5, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(326962, 3229927560, 0),
  (351256, 3209707089, 4)]),
  ([(4, .cols .cell .cell), (5, .cols (.cols (.cols .cell .cell) .cell) .cell)], []),
  ([(2, .cols .cell .cell), (4, .cols (.cols .cell .cell) .cell), (5, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))), (3, .cols (.cols .cell (.cols .cell (.cols .cell (.cols (.rows .cell .cell)
  .cell)))) .cell), (4, .cols (.cols .cell .cell) .cell), (5, .cols (.cols .cell .cell) .cell)], [(1203323, 3218385282, 3)]),
  ([(2, .cols .cell .cell), (4, .cols .cell .cell), (5, .cols (.cols .cell .cell) .cell)], []),
  ([(2, .cols .cell .cell), (3, .cols .cell .cell), (4, .cols .cell .cell), (5, .cols (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell)
  (.cols .cell .cell))], []),
  ([(4, .cols .cell .cell), (5, .cols (.cols .cell .cell) .cell)], []),
  ([(4, .cols (.cols .cell (.cols .cell .cell)) .cell), (5, .cols (.cols .cell .cell) .cell)], [(2186344, 3215926428, 3), (2235623, 3224756341, 1)]),
  ([(2, .cols .cell .cell), (4, .cols .cell (.cols .cell .cell)), (5, .cols (.cols .cell .cell) .cell)], []),
  ([(5, .cols (.cols .cell .cell) .cell)], []),
  ([(5, .cols (.cols .cell .cell) .cell)], [(2997344, 3214635242, 3)]),
  ([(2, .cols (.cols .cell .cell) .cell), (3, .cols .cell .cell), (4, .cols .cell .cell), (5, .cols (.cols .cell .cell) .cell)], [(3300356, 3199546368,
  4)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols (.cols (.rows (.rows .cell .cell) .cell) .cell) .cell))))), (2, .cols (.cols .cell
  .cell) .cell), (4, .cols .cell .cell), (5, .cols (.cols .cell .cell) .cell)], [(3439634, 3203093877, 4)]),
  ([(3, .cols .cell (.cols (.cols .cell .cell) .cell)), (4, .cols .cell .cell), (5, .cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell))],
  [(3783722, 3206795616, 4)]),
  ([(3, .cols .cell .cell), (4, .cols .cell (.cols .cell .cell)), (5, .cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) (.cols (.cols
  .cell .cell) .cell))], [(3955778, 3210232749, 3)])]

theorem run10_17Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 6 33 10 6 7 254207 0 10 5 1024 7167 7487 [(2, 0), (3, 0), (4, 0), (4,
  1), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6)] [(6, 5)] run10_17Hard run10_17Cuts 0 16 = true := by decide +kernel

theorem run10_17Table : hardAll true 74 0 run10_17Hard = true := by decide +kernel

theorem run10_17Codes : codes true 74 0 run10_17Cuts = true := by decide +kernel

def run10_18Hard : List Nat := []

def run10_18Cuts : Marks := [([(9, .cols (.cols .cell .cell) .cell)], [(163437, 3243470168, 10), (229125, 3251412766, 3)]),
  ([(1, .cols (.cols .cell .cell) .cell)], [(384814, 3254752831, 1)]),
  ([], []),
  ([(10, .cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))], [(1031788, 3243315627, 10)]),
  ([], []),
  ([], []),
  ([(9, .cols (.cols .cell (.cols .cell .cell)) .cell), (19, .cols (.cols .cell .cell) .cell)], [(1613376, 3241145957, 11), (1834339, 3231387548, 18)]),
  ([], []),
  ([], []),
  ([], [(2530705, 3233184736, 17)]),
  ([], []),
  ([], [(3030640, 3243328252, 10)]),
  ([], []),
  ([(15, .cols .cell .cell)], []),
  ([], []),
  ([], [(4103964, 3252949171, 2)])]

theorem run10_18Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 6 33 10 6 7 254207 0 10 5 1024 7487 7999 [(5, 1), (5, 2), (5, 3), (5,
  4), (5, 5), (5, 6)] [(6, 1), (5, 10), (4, 8)] run10_18Hard run10_18Cuts 0 16 = true := by decide +kernel

theorem run10_18Table : hardAll true 74 0 run10_18Hard = true := by decide +kernel

theorem run10_18Codes : codes true 74 0 run10_18Cuts = true := by decide +kernel

def run10_19Hard : List Nat := []

def run10_19Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [(1040235, 3258940447, 22)]),
  ([], []),
  ([], []),
  ([], [(1580881, 3256781791, 24)]),
  ([], []),
  ([(26, .cols .cell .cell)], []),
  ([], []),
  ([], [(2654173, 3278034459, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run10_19Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 4 33 10 6 7 254207 0 10 5 1024 7999 8159 [(5, 1), (5, 2), (5, 3), (5,
  4)] [(4, 2), (3, 10), (2, 10), (1, 4)] run10_19Hard run10_19Cuts 0 16 = true := by decide +kernel

theorem run10_19Table : hardAll true 74 0 run10_19Hard = true := by decide +kernel

theorem run10_19Codes : codes true 74 0 run10_19Cuts = true := by decide +kernel

def run10_20Hard : List Nat := []

def run10_20Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(2498552, 3296605049, 7)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run10_20Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 1 33 10 6 7 254207 0 10 5 1024 8159 8192 [(5, 0), (5, 1)] [(1, 7), (0,
  19)] run10_20Hard run10_20Cuts 0 16 = true := by decide +kernel

theorem run10_20Table : hardAll true 74 0 run10_20Hard = true := by decide +kernel

theorem run10_20Codes : codes true 74 0 run10_20Cuts = true := by decide +kernel

def run10_21Hard : List Nat := []

def run10_21Cuts : Marks := [([], []),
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
  ([], [(8060951, 1135993482, 7)]),
  ([], [])]

theorem run10_21Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 1 33 10 6 7 254207 0 10 5 1024 1 39 [(5, 0), (5, 1)] [(0, 18), (1,
  10)] run10_21Hard run10_21Cuts 16 32 = true := by decide +kernel

theorem run10_21Table : hardAll true 74 0 run10_21Hard = true := by decide +kernel

theorem run10_21Codes : codes true 74 0 run10_21Cuts = true := by decide +kernel

def run10_22Hard : List Nat := []

def run10_22Cuts : Marks := [([(6, .cols .cell .cell)], []),
  ([], [(4669577, 1116093142, 7)]),
  ([], [(4767888, 1115712765, 6)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(7, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7438494, 1114466213, 5)]),
  ([], []),
  ([], []),
  ([], [(8323254, 1112685632, 3)])]

theorem run10_22Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 4 33 10 6 7 254207 0 10 5 1024 39 239 [(5, 1), (5, 2), (5, 3), (5, 4)]
  [(2, 10), (3, 10), (4, 5)] run10_22Hard run10_22Cuts 16 32 = true := by decide +kernel

theorem run10_22Table : hardAll true 74 0 run10_22Hard = true := by decide +kernel

theorem run10_22Codes : codes true 74 0 run10_22Cuts = true := by decide +kernel

end AsIf.Digamma
