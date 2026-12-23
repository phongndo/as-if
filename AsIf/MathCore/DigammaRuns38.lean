import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run11. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run11_8Hard : List Nat := [60935, 77315, 175635, 220676, 511494]

def run11_8Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.rows (.cols .cell .cell) .cell) (.rows (.cols (.rows (.rows .cell .cell) .cell) (.rows (.rows (.rows (.rows (.rows
  (.rows .cell .cell) .cell) .cell) .cell) .cell) .cell)) .cell)) (.cols (.rows (.cols (.rows (.rows (.rows (.rows .cell (.rows .cell .cell)) (.rows
  .cell (.rows .cell (.rows .cell .cell)))) (.rows (.rows (.rows .cell (.rows .gone .cell)) (.rows (.rows .cell .cell) (.rows .cell .cell))) (.rows
  .cell .cell))) (.rows (.rows .cell (.rows .cell .cell)) .cell)) (.rows .cell (.rows (.rows .cell (.rows .cell .cell)) (.rows (.rows (.rows .cell
  (.rows .cell .cell)) (.rows (.rows .cell .gone) (.rows .cell .cell))) (.rows (.rows .cell .cell) (.rows .cell .cell)))))) (.cols (.rows (.rows .cell
  .cell) .cell) (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell) (.rows .cell .cell)))) (.rows (.cols .cell .cell) (.cols (.rows (.rows .cell
  (.rows .cell (.rows (.rows (.rows .gone .cell) (.rows .cell .cell)) (.rows .cell .cell)))) (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell)
  (.rows (.rows .cell .cell) .cell))) (.rows (.rows .cell .cell) (.rows .cell (.rows .cell (.rows (.rows .cell .cell) (.rows (.rows .cell .gone)
  (.rows .cell .cell)))))))))) (.cols (.cols (.rows .cell (.cols (.rows (.rows .cell (.rows .cell (.rows .cell (.rows .cell .cell)))) .cell) (.rows
  .cell .cell))) (.rows (.cols (.rows (.rows .cell .cell) .cell) .cell) (.cols (.rows .cell (.rows .cell (.rows .cell .cell))) .cell))) (.cols (.rows
  .cell (.cols .cell (.rows .cell (.rows .cell .cell)))) .cell))) (.cols (.cols (.cols .cell .cell) (.cols (.rows (.cols .cell .cell) .cell) (.rows
  .cell .cell))) .cell))], [(81411, 970277395, 0), (89603, 984874507, 0), (151043, 1007470130, 0), (364037, 3107656065, 0), (450054, 3152791256, 0),
  (462336, 1036029902, 0), (462352, 3191179684, 0), (515590, 960990222, 0)])]

theorem run11_8Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 3 33 10 7 8 520319 0 11 7 2048 3583 3615 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (5, 0), (6, 0), (6, 1), (7, 1), (7, 3)] [(5, 1)] run11_8Hard run11_8Cuts 0 1 = true := by decide +kernel

theorem run11_8Table : hardAll true 75 0 run11_8Hard = true := by decide +kernel

theorem run11_8Codes : codes true 75 0 run11_8Cuts = true := by decide +kernel

def run11_9Hard : List Nat := [527881, 753160]

def run11_9Cuts : Marks := [([(1, .cols (.cols (.cols (.cols .cell (.rows .cell .cell)) (.cols (.rows (.cols (.rows .cell .cell) (.rows (.rows .cell .cell) .cell)) .cell) (.rows
  (.cols (.rows .cell .cell) (.rows (.rows (.rows (.rows (.rows (.rows .cell .cell) .cell) (.rows .cell .cell)) (.rows (.rows .cell .cell) (.rows
  .cell (.rows .cell .cell)))) .cell) (.rows .cell .cell))) (.cols .cell (.rows .cell .cell))))) (.cols (.cols (.rows (.cols (.rows (.rows .cell
  (.rows (.rows .cell .cell) (.rows .cell (.rows .cell (.rows .cell .cell))))) (.rows (.rows (.rows (.rows (.rows .cell .cell) (.rows .gone .cell))
  (.rows (.rows .cell .cell) .cell)) (.rows .cell .cell)) (.rows (.rows (.rows .cell .cell) .cell) .cell))) (.rows .cell (.rows .cell .cell))) (.cols
  (.rows (.rows .cell .cell) .cell) (.rows (.rows (.rows (.rows .cell (.rows .cell (.rows .cell .gone))) (.rows (.rows (.rows .cell .cell) .cell)
  .cell)) (.rows (.rows .cell .cell) .cell)) (.rows (.rows .cell (.rows .cell (.rows .cell .cell))) .cell)))) (.rows (.cols .cell .cell) (.cols (.rows
  (.rows (.rows .cell .cell) .cell) (.rows (.rows (.rows .cell .cell) (.rows .cell (.rows (.rows .cell .cell) (.rows .gone .cell)))) (.rows (.rows
  (.rows (.rows .cell .cell) .cell) .cell) (.rows .cell .cell)))) (.rows .cell .cell)))) (.cols (.rows .cell (.cols (.rows (.rows .cell .cell) .cell)
  .cell)) .cell))) (.cols (.cols (.cols .cell .cell) (.cols (.rows (.cols .cell (.rows (.rows .cell .cell) .cell)) .cell) .cell)) (.cols .cell
  .cell)))], [(527878, 986556633, 0), (581126, 1006008671, 0), (667143, 962087704, 0), (765451, 3177824053, 0), (806406, 1023697821, 0), (818696,
  3103673058, 0), (826886, 1024294907, 0), (835080, 987305386, 0), (867848, 1001026385, 0), (941577, 3145491462, 0), (978441, 952061532, 0)])]

theorem run11_9Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 2 33 10 7 8 520319 0 11 7 2048 3583 3615 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (5, 0), (6, 0), (6, 1), (7, 1), (7, 2)] [(5, 1)] run11_9Hard run11_9Cuts 1 2 = true := by decide +kernel

theorem run11_9Table : hardAll true 75 0 run11_9Hard = true := by decide +kernel

theorem run11_9Codes : codes true 75 0 run11_9Cuts = true := by decide +kernel

def run11_10Hard : List Nat := [1469964]

def run11_10Cuts : Marks := [([(1, .cols (.cols (.cols .cell (.cols (.rows .cell (.cols .cell (.rows .cell (.rows .cell .cell)))) (.rows (.cols .cell .cell) .cell))) (.cols
  (.cols (.rows (.cols (.rows .cell .cell) (.rows (.rows .cell .cell) .cell)) (.cols .cell (.rows .cell .cell))) (.rows (.cols (.rows (.rows (.rows
  .cell .cell) .cell) .cell) (.rows (.rows (.rows (.rows .cell (.rows .cell .cell)) .cell) (.rows (.rows (.rows .cell (.rows .cell .cell)) (.rows
  (.rows .cell .gone) (.rows .cell .cell))) (.rows (.rows .cell (.rows .cell .cell)) (.rows .cell .cell)))) (.rows (.rows (.rows .cell .cell) .cell)
  .cell))) (.cols .cell (.rows .cell .cell)))) (.cols (.rows (.cols (.rows .cell (.rows .cell (.rows .cell (.rows .cell (.rows (.rows .cell .gone)
  (.rows .cell .cell)))))) .cell) (.cols (.rows (.rows (.rows (.rows (.rows .cell .cell) .cell) (.rows (.rows .cell .cell) .cell)) (.rows .cell
  .cell)) (.rows .cell .cell)) (.rows (.rows .cell (.rows (.rows .cell .cell) (.rows .cell .cell))) (.rows (.rows (.rows .cell (.rows (.rows .cell
  .cell) (.rows .gone .cell))) (.rows (.rows .cell .cell) .cell)) (.rows (.rows .cell .cell) .cell))))) (.rows .cell (.cols (.rows .cell (.rows .cell
  .cell)) .cell))))) (.cols (.cols (.cols .cell (.rows .cell (.cols .cell .cell))) (.cols (.rows (.cols .cell .cell) .cell) .cell)) (.cols .cell
  .cell)))], [(1060361, 1007689904, 0), (1064468, 3191491496, 0), (1084937, 1010478390, 0), (1089025, 1041592340, 0), (1138186, 3092726624, 0),
  (1142285, 3176237788, 0), (1146378, 978571488, 0), (1150474, 983707756, 0), (1158666, 990467821, 0), (1281547, 3138537584, 0), (1302027, 3103078657,
  0), (1400333, 3167242359, 0), (1404427, 1009403024, 0), (1523212, 1001167952, 0)])]

theorem run11_10Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 2 33 10 7 8 520319 0 11 7 2048 3583 3615 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (5, 0), (6, 0), (6, 1), (7, 1), (7, 2)] [(5, 1)] run11_10Hard run11_10Cuts 2 3 = true := by decide +kernel

theorem run11_10Table : hardAll true 75 0 run11_10Hard = true := by decide +kernel

theorem run11_10Codes : codes true 75 0 run11_10Cuts = true := by decide +kernel

def run11_11Hard : List Nat := [1641997]

def run11_11Cuts : Marks := [([(1, .cols (.cols (.cols .cell (.cols .cell (.rows .cell .cell))) (.cols (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) (.rows (.cols .cell
  .cell) (.cols .cell (.rows (.rows .cell .cell) .cell)))) (.cols (.rows (.cols (.rows (.rows .cell (.rows .cell .cell)) .cell) (.rows (.rows .cell
  .cell) .cell)) (.cols .cell (.rows .cell .cell))) (.rows (.cols (.rows (.rows (.rows .cell (.rows .cell .cell)) (.rows (.rows (.rows (.rows .gone
  .cell) (.rows .cell .cell)) (.rows .cell .cell)) (.rows .cell .cell))) (.rows (.rows .cell (.rows .cell .cell)) .cell)) (.rows .cell (.rows .cell
  (.rows (.rows .cell .cell) (.rows (.rows .cell (.rows .cell .gone)) (.rows (.rows .cell .cell) (.rows .cell .cell))))))) (.cols (.rows (.rows (.rows
  .cell .cell) .cell) (.rows (.rows (.rows .cell .cell) .cell) .cell)) (.rows (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell) (.rows (.rows
  .cell .cell) .cell)) (.rows .cell .cell))))))) (.cols (.cols (.cols (.rows (.cols (.rows .cell (.rows .cell .cell)) .cell) (.cols (.rows (.rows
  .cell (.rows .cell .cell)) (.rows (.rows (.rows .cell (.rows .cell .gone)) (.rows (.rows (.rows .cell .cell) (.rows .cell .cell)) (.rows .cell
  .cell))) (.rows (.rows (.rows .cell .cell) .cell) .cell))) .cell)) (.rows .cell (.cols .cell .cell))) (.cols (.rows .cell (.cols (.rows .cell .cell)
  .cell)) .cell)) (.cols (.cols .cell .cell) .cell)))], [(1637901, 3120084098, 0), (1646093, 968058062, 0), (1658376, 1035105313, 0), (1805837,
  1015294162, 0), (1818126, 937724790, 0), (1859099, 3194527794, 0), (1879566, 1002799818, 0), (1941007, 3148901558, 0), (1945091, 1045169601, 0),
  (1973775, 3138474715, 0), (1994255, 3112124305, 0), (1998351, 958283633, 0), (2043409, 3170477281, 0), (2088469, 3183897243, 0), (2096661,
  3183792360, 0)])]

theorem run11_11Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 2 33 10 7 8 520319 0 11 7 2048 3583 3615 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (5, 0), (6, 0), (6, 1), (7, 1), (7, 2)] [(5, 1)] run11_11Hard run11_11Cuts 3 4 = true := by decide +kernel

theorem run11_11Table : hardAll true 75 0 run11_11Hard = true := by decide +kernel

theorem run11_11Codes : codes true 75 0 run11_11Cuts = true := by decide +kernel

def run11_12Hard : List Nat := [2559506]

def run11_12Cuts : Marks := [([(1, .cols (.cols (.cols .cell (.cols .cell (.rows .cell .cell))) (.cols (.cols (.rows .cell .cell) (.rows .cell .cell)) (.cols (.rows .cell .cell)
  (.rows (.cols .cell (.rows (.rows (.rows .cell (.rows (.rows .cell (.rows .cell .cell)) .cell)) .cell) .cell)) (.cols .cell (.rows .cell .cell))))))
  (.cols (.cols (.cols (.rows (.cols (.rows (.rows .cell .cell) .cell) (.rows (.rows (.rows .cell (.rows (.rows .cell .cell) .cell)) (.rows (.rows
  (.rows .cell (.rows .cell .gone)) (.rows (.rows .cell .cell) .cell)) (.rows (.rows .cell .cell) .cell))) (.rows (.rows .cell .cell) .cell))) (.cols
  .cell (.rows .cell .cell))) (.rows (.cols (.rows .cell (.rows .cell (.rows .cell (.rows .cell (.rows .cell (.rows .cell .cell)))))) .cell) (.cols
  (.rows (.rows (.rows (.rows (.rows (.rows .cell .gone) (.rows .cell .cell)) (.rows .cell .cell)) (.rows (.rows .cell .cell) .cell)) (.rows .cell
  .cell)) (.rows .cell .cell)) (.rows (.rows .cell (.rows .cell .cell)) (.rows (.rows .cell (.rows .cell (.rows .cell (.rows .cell .gone)))) (.rows
  (.rows (.rows (.rows .gone .cell) .cell) (.rows .cell .cell)) (.rows .cell .cell))))))) (.cols (.rows (.cols (.rows .cell .cell) .cell) (.cols
  (.rows .cell .cell) .cell)) .cell)) (.cols (.cols .cell (.rows (.cols .cell .cell) .cell)) (.cols .cell .cell))))], [(2154000, 3139348800, 0),
  (2178576, 3099793611, 0), (2366993, 948729011, 0), (2379281, 983460148, 0), (2412049, 998975042, 0), (2522642, 3142459978, 0), (2547214, 1032672541,
  0), (2555410, 3105517191, 0), (2592268, 1037862040, 0)])]

theorem run11_12Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 2 33 10 7 8 520319 0 11 7 2048 3583 3615 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (5, 0), (6, 0), (6, 1), (7, 1), (7, 2)] [(5, 1)] run11_12Hard run11_12Cuts 4 5 = true := by decide +kernel

theorem run11_12Table : hardAll true 75 0 run11_12Hard = true := by decide +kernel

theorem run11_12Codes : codes true 75 0 run11_12Cuts = true := by decide +kernel

def run11_13Hard : List Nat := []

def run11_13Cuts : Marks := [([(1, .cols (.cols (.cols (.cols .cell (.rows .cell .cell)) .cell) (.cols .cell (.cols (.rows .cell .cell) (.rows .cell .cell)))) (.cols (.cols
  (.cols (.rows .cell .cell) (.rows (.cols (.rows .cell .cell) (.rows (.rows (.rows .cell .cell) .cell) .cell)) (.cols .cell (.rows .cell .cell))))
  (.cols (.rows (.cols (.rows (.rows (.rows .cell (.rows (.rows .cell .cell) .cell)) (.rows (.rows .cell .cell) (.rows (.rows .cell .cell) (.rows
  .cell (.rows .cell .gone))))) (.rows (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell) (.rows (.rows .cell (.rows .cell .cell)) .cell)) (.rows
  (.rows .cell .cell) .cell))) (.rows (.rows .cell .cell) .cell)) (.cols (.rows (.rows .cell .cell) .cell) (.rows (.rows (.rows .cell (.rows (.rows
  .cell (.rows .cell .cell)) (.rows (.rows .cell .cell) (.rows .cell .gone)))) (.rows (.rows (.rows (.rows .gone .cell) .cell) (.rows .cell (.rows
  .cell .cell))) .cell)) (.rows (.rows (.rows .cell .cell) .cell) .cell)))) (.rows (.cols .cell (.rows (.rows .cell (.rows .cell .cell)) .cell))
  (.cols (.rows .cell (.rows (.rows .cell (.rows .cell .cell)) (.rows (.rows .cell (.rows .cell (.rows .cell .cell))) (.rows .cell .cell)))) (.rows
  .cell (.rows .cell .cell)))))) (.cols (.cols (.rows .cell (.cols (.rows (.rows .cell .cell) .cell) .cell)) .cell) (.cols .cell .cell))))],
  [(2645519, 1031283711, 0), (2698761, 1043117750, 0), (2747923, 3116083187, 0), (2752019, 925065127, 0), (2792979, 997268130, 0), (2919962,
  3185722498, 0), (2948628, 3110026751, 0), (2952724, 958100817, 0), (2973210, 3185092111, 0), (2993685, 3160791948, 0), (3018260, 1002545435, 0),
  (3091987, 1022773446, 0), (3116565, 3143096077, 0), (3116567, 3172991738, 0), (3128853, 3138512139, 0)])]

theorem run11_13Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 2 33 10 7 8 520319 0 11 7 2048 3583 3615 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (5, 0), (6, 0), (6, 1), (7, 1), (7, 2)] [(5, 1)] run11_13Hard run11_13Cuts 5 6 = true := by decide +kernel

theorem run11_13Table : hardAll true 75 0 run11_13Hard = true := by decide +kernel

theorem run11_13Codes : codes true 75 0 run11_13Cuts = true := by decide +kernel

def run11_14Hard : List Nat := []

def run11_14Cuts : Marks := [([(1, .cols (.cols .cell (.cols .cell (.cols (.rows .cell .cell) (.rows .cell (.cols .cell (.rows .cell .cell)))))) (.cols (.cols (.cols (.rows
  (.cols .cell .cell) .cell) (.rows .cell .cell)) (.cols (.rows (.cols (.rows .cell .cell) (.rows (.rows .cell .cell) .cell)) (.cols .cell (.rows
  (.rows .cell .cell) .cell))) (.rows (.cols (.rows (.rows (.rows (.rows (.rows (.rows .cell .gone) (.rows .cell .cell)) (.rows (.rows .cell .cell)
  .cell)) (.rows (.rows .cell .cell) .cell)) (.rows .cell .cell)) (.rows .cell .cell)) (.rows .cell (.rows (.rows .cell (.rows .cell (.rows .cell
  .cell))) (.rows (.rows (.rows .cell .cell) (.rows (.rows .gone .cell) (.rows .cell .cell))) (.rows (.rows .cell (.rows .cell .cell)) .cell)))))
  (.cols (.rows .cell .cell) (.rows (.rows (.rows (.rows .cell .cell) (.rows (.rows .cell .cell) .cell)) .cell) (.rows .cell .cell)))))) (.cols (.cols
  (.rows (.cols (.rows (.rows (.rows .cell .cell) .cell) .cell) .cell) (.cols (.rows (.rows .cell (.rows (.rows (.rows .cell (.rows .cell .cell))
  .cell) (.rows .cell (.rows .cell .cell)))) (.rows (.rows (.rows (.rows .cell .cell) (.rows .cell (.rows .cell .cell))) (.rows (.rows (.rows .gone
  .cell) (.rows .cell .cell)) (.rows .cell .cell))) (.rows (.rows .cell .cell) .cell))) .cell)) (.rows (.cols .cell .cell) (.cols (.rows .cell .cell)
  .cell))) (.cols (.rows .cell (.cols .cell (.rows .cell .cell))) .cell))))], [(3153429, 3100067826, 0), (3157525, 965225436, 0), (3247621,
  1049734671, 0), (3284501, 1010264937, 0), (3354134, 3124366680, 0), (3358230, 3116190300, 0), (3362326, 3075558203, 0), (3366422, 967845211, 0),
  (3374614, 981947643, 0), (3382803, 1029805695, 0), (3395099, 3182642681, 0), (3427862, 1001770311, 0), (3534358, 1013833730, 0), (3575319,
  937557093, 0), (3579415, 968986410, 0), (3591703, 985063366, 0), (3636764, 3182371228, 0), (3649047, 1003104657, 0)])]

theorem run11_14Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 3 33 10 7 8 520319 0 11 7 2048 3583 3615 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (5, 0), (6, 0), (6, 1), (7, 1), (7, 2), (7, 3)] [(5, 1)] run11_14Hard run11_14Cuts 6 7 = true := by decide +kernel

theorem run11_14Table : hardAll true 75 0 run11_14Hard = true := by decide +kernel

theorem run11_14Codes : codes true 75 0 run11_14Cuts = true := by decide +kernel

def run11_15Hard : List Nat := [3792408]

def run11_15Cuts : Marks := [([(1, .cols (.cols .cell (.cols .cell .cell)) (.cols (.cols (.cols .cell (.rows (.cols (.rows .cell (.rows (.rows (.rows .cell .cell) .cell) .cell))
  .cell) .cell)) (.cols (.rows (.cols (.rows .cell .cell) .cell) .cell) (.rows (.cols (.rows .cell .cell) (.rows (.rows .cell .cell) .cell)) .cell)))
  (.cols (.cols (.rows (.cols (.rows (.rows .cell .cell) (.rows .cell .cell)) (.rows (.rows (.rows (.rows .cell (.rows .cell .cell)) .cell) (.rows
  .cell (.rows (.rows .cell (.rows .cell .cell)) (.rows (.rows .cell .gone) (.rows .cell .cell))))) (.rows (.rows (.rows (.rows .cell .cell) .cell)
  (.rows (.rows (.rows .cell .cell) .cell) .cell)) (.rows .cell (.rows .cell .cell))))) (.cols (.rows .cell .cell) (.rows (.rows (.rows .cell .cell)
  .cell) (.rows .cell .cell)))) (.rows (.cols (.rows (.rows (.rows .cell .cell) .cell) (.rows .cell .cell)) .cell) (.cols (.rows (.rows .cell (.rows
  (.rows (.rows .cell (.rows .cell .gone)) (.rows (.rows .cell .cell) (.rows .cell .cell))) (.rows .cell (.rows .cell .cell)))) (.rows (.rows (.rows
  .cell .cell) .cell) (.rows .cell .cell))) (.rows .cell (.rows .cell (.rows .cell (.rows .cell (.rows .cell .cell)))))))) (.cols (.rows (.cols .cell
  .cell) (.cols .cell .cell)) (.rows (.cols .cell .cell) (.cols .cell .cell))))))], [(3808792, 984758095, 0), (3833368, 995950503, 0), (3903002,
  3168687628, 0), (4009497, 3116957294, 0), (4013593, 3093215539, 0), (4021785, 975119809, 0), (4029977, 983960813, 0), (4132375, 1027243209, 0),
  (4148735, 1055574345, 0)])]

theorem run11_15Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 3 33 10 7 8 520319 0 11 7 2048 3583 3615 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (5, 0), (6, 0), (6, 1), (7, 1), (7, 2), (7, 3)] [(5, 1)] run11_15Hard run11_15Cuts 7 8 = true := by decide +kernel

theorem run11_15Table : hardAll true 75 0 run11_15Hard = true := by decide +kernel

theorem run11_15Codes : codes true 75 0 run11_15Cuts = true := by decide +kernel

def run11_16Hard : List Nat := [1183272, 1486417]

def run11_16Cuts : Marks := [([(3, .cols (.cols .cell (.cols .cell .cell)) .cell), (4, .cols .cell .cell), (5, .cols (.cols .cell .cell) .cell)], []),
  ([(3, .cols .cell .cell), (4, .cols .cell .cell), (5, .cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell))], []),
  ([(2, .cols .cell .cell), (3, .cols .cell .cell), (4, .cols .cell (.cols .cell .cell)), (5, .cols (.cols (.cols .cell .cell) (.cols .cell (.cols .cell
  .cell))) (.cols (.cols .cell .cell) .cell))], [(1531432, 3204498557, 4)]),
  ([(2, .cols .cell .cell), (3, .cols .cell .cell), (4, .cols .cell .cell), (5, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell)],
  [(1580577, 3199933988, 4), (1621566, 3211768695, 4), (1658432, 3212416376, 3)]),
  ([(2, .cols (.cols .cell .cell) .cell), (4, .cols (.cols (.cols .cell (.cols (.rows (.cols .cell (.rows .cell (.rows (.rows .cell (.rows .cell .cell))
  .cell))) .cell) .cell)) .cell) (.cols .cell .cell)), (5, .cols (.cols .cell (.cols (.cols .cell (.rows .cell .cell)) .cell)) (.cols (.cols (.cols
  .cell .cell) .cell) .cell))], [(2350637, 3204795548, 4), (2420399, 3229622680, 0), (2608758, 3221988634, 2)]),
  ([(2, .cols .cell .cell), (3, .cols .cell (.cols .cell (.cols .cell .cell))), (4, .cols .cell (.cols .cell .cell)), (5, .cols (.cols (.cols .cell
  (.cols .cell .cell)) (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell))], [(2727514, 3216683028, 3), (2752034, 3196834743, 4), (2846253,
  3203629256, 4), (3100194, 3195545075, 4)]),
  ([(1, .cols .cell (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell)), (3, .cols .cell .cell), (4, .cols (.cols .cell .cell) .cell), (5,
  .cols (.cols (.cols .cell .cell) (.cols .cell .cell)) .cell)], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell))), (3, .cols .cell .cell), (4, .cols (.cols .cell .cell) .cell), (5, .cols (.cols (.cols (.cols
  (.rows .cell (.cols .cell (.rows (.rows .cell .cell) .cell))) .cell) (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell .cell))], [(3739215,
  3213808289, 3), (3804727, 3206023619, 4), (4058733, 3219703689, 2), (4189738, 3197878255, 4)])]

theorem run11_16Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 5 33 10 7 8 520319 0 11 7 2048 3615 3775 [(2, 0), (3, 0), (4, 0), (5,
  0), (6, 0), (6, 1), (7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5)] [(5, 5)] run11_16Hard run11_16Cuts 0 8 = true := by decide +kernel

theorem run11_16Table : hardAll true 75 0 run11_16Hard = true := by decide +kernel

theorem run11_16Codes : codes true 75 0 run11_16Cuts = true := by decide +kernel

def run11_17Hard : List Nat := []

def run11_17Cuts : Marks := [([], [(274137, 3233787369, 28)]),
  ([(27, .cols .cell (.cols .cell (.cols .cell .cell)))], [(536460, 3252436487, 14), (687894, 3239693269, 24)]),
  ([(19, .cols .cell .cell)], [(1056649, 3251938820, 14)]),
  ([], [(1638201, 3242846711, 22), (2068265, 3241182980, 23)]),
  ([], [(2412496, 3264927130, 1), (2592690, 3258071393, 9)]),
  ([], [(2879362, 3250840813, 15)]),
  ([(21, .cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell))], []),
  ([], [(3723127, 3249429862, 16)])]

theorem run11_17Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 4 33 10 7 8 520319 0 11 7 2048 3775 4055 [(7, 0), (7, 1), (7, 2), (7,
  3), (7, 4)] [(4, 10), (3, 10), (2, 10)] run11_17Hard run11_17Cuts 0 8 = true := by decide +kernel

theorem run11_17Table : hardAll true 75 0 run11_17Hard = true := by decide +kernel

theorem run11_17Codes : codes true 75 0 run11_17Cuts = true := by decide +kernel

def run11_18Hard : List Nat := []

def run11_18Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3338208, 3270510445, 25)]),
  ([], [(3776495, 3278433880, 16), (3813368, 3288071997, 7)])]

theorem run11_18Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 1 33 10 7 8 520319 0 11 7 2048 4055 4096 [(7, 0), (7, 1)] [(1, 11),
  (0, 19)] run11_18Hard run11_18Cuts 0 8 = true := by decide +kernel

theorem run11_18Table : hardAll true 75 0 run11_18Hard = true := by decide +kernel

theorem run11_18Codes : codes true 75 0 run11_18Cuts = true := by decide +kernel

def run11_19Hard : List Nat := []

def run11_19Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(6406242, 1111991081, 0)]),
  ([], []),
  ([], []),
  ([], [])]

theorem run11_19Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 3 33 10 7 8 520319 0 11 7 2048 1 103 [(7, 0), (7, 1), (7, 2), (7, 3)]
  [(0, 18), (1, 10), (2, 10), (3, 3)] run11_19Hard run11_19Cuts 8 16 = true := by decide +kernel

theorem run11_19Table : hardAll true 75 0 run11_19Hard = true := by decide +kernel

theorem run11_19Codes : codes true 75 0 run11_19Cuts = true := by decide +kernel

def run11_20Hard : List Nat := []

def run11_20Cuts : Marks := [([], []),
  ([], [(5222598, 1105532750, 13)]),
  ([], []),
  ([], []),
  ([], []),
  ([(15, .cols .cell .cell)], []),
  ([], []),
  ([], [])]

theorem run11_20Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 5 33 10 7 8 520319 0 11 7 2048 103 511 [(7, 3), (7, 4), (7, 5)] [(3,
  7), (4, 10), (5, 6)] run11_20Hard run11_20Cuts 8 16 = true := by decide +kernel

theorem run11_20Table : hardAll true 75 0 run11_20Hard = true := by decide +kernel

theorem run11_20Codes : codes true 75 0 run11_20Cuts = true := by decide +kernel

def run11_21Hard : List Nat := []

def run11_21Cuts : Marks := [([], [(4317747, 1097709545, 10), (4694802, 1095377396, 5)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(6484761, 1095457243, 5)]),
  ([], [(6881987, 1096221189, 6), (7336805, 1094972402, 4)]),
  ([], []),
  ([], [])]

theorem run11_21Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 6 33 10 7 8 520319 0 11 7 2048 511 1151 [(7, 5), (7, 6)] [(5, 4), (6,
  8)] run11_21Hard run11_21Cuts 8 16 = true := by decide +kernel

theorem run11_21Table : hardAll true 75 0 run11_21Hard = true := by decide +kernel

theorem run11_21Codes : codes true 75 0 run11_21Cuts = true := by decide +kernel

end AsIf.Digamma
