import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run7. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run7_9Hard : List Nat := []

def run7_9Cuts : Marks := [([(1, .cols .cell .cell)], []),
  ([(1, .cols .cell (.cols .cell (.cols (.cols .cell (.cols .cell (.rows .cell .cell))) .cell)))], [(511316, 1057491078, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], []),
  ([(1, .cols (.cols .cell .cell) (.cols .cell (.cols .cell (.cols .cell .cell))))], []),
  ([(1, .cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell))], [(1101651, 1052284458, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], []),
  ([(1, .cols .cell .cell)], []),
  ([(1, .cols .cell (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)))], [(1888105, 1054595064, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))], []),
  ([], []),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([], []),
  ([(1, .cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell))], []),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([], [])]

theorem run7_9Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 10 33 11 7 7 198655 0 7 2 128 52223 53247 [(1, 5), (2, 5), (2, 6), (2,
  7), (2, 8), (2, 9), (2, 10)] [(10, 1)] run7_9Hard run7_9Cuts 0 16 = true := by decide +kernel

theorem run7_9Table : hardAll true 71 0 run7_9Hard = true := by decide +kernel

theorem run7_9Codes : codes true 71 0 run7_9Cuts = true := by decide +kernel

def run7_10Hard : List Nat := [184618]

def run7_10Cuts : Marks := [([(1, .cols (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) (.rows (.cols (.rows .cell
  .cell) (.rows (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell)) (.cols .cell (.rows .cell .cell)))) (.cols (.rows (.cols (.rows (.cols (.cols
  (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell .cell)) .cell) (.rows (.cols .cell .cell) (.cols (.cols (.cols (.cols .cell
  .cell) (.cols .cell .cell)) (.cols .cell (.cols .cell .cell))) (.cols .cell (.cols .cell .cell))))) (.cols (.rows .cell .cell) (.rows (.cols .cell
  (.cols .cell .cell)) .cell))) (.rows (.cols (.rows (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)) .cell) (.cols (.rows (.cols (.cols (.cols
  (.cols .cell .cell) .cell) (.cols .cell .cell)) (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols .cell (.cols .cell (.cols .cell (.cols .cell
  .gone))))) (.rows (.cols .cell .cell) (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)) (.cols .cell .cell))))))) (.cols (.cols
  (.rows .cell (.cols (.rows .cell (.cols .cell .cell)) .cell)) (.rows .cell .cell)) (.cols .cell .cell)))) (.cols (.cols (.cols (.cols (.rows .cell
  (.cols .cell .cell)) .cell) .cell) .cell) (.cols .cell (.cols (.cols .cell .cell) .cell))))], [(53565, 991199913, 0), (53568, 977284225, 0),
  (119124, 3136035227, 0), (119314, 3184396233, 0), (184473, 1036884835, 0), (184663, 999099953, 0), (184670, 976934611, 0), (184754, 3173963252, 0),
  (250186, 1016592848, 0), (250219, 986979383, 0), (250222, 949795784, 0), (250223, 3118900810, 0), (250330, 3177525971, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols (.cols (.rows .cell .cell) .cell) (.cols (.rows (.cols (.rows .cell .cell) .cell)
  .cell) (.rows (.cols (.rows .cell .cell) (.rows (.cols (.cols .cell .cell) (.cols .cell (.cols .cell (.cols .cell .cell)))) .cell)) (.cols (.rows
  .cell .cell) .cell)))) (.cols (.cols (.rows (.cols (.rows (.cols (.cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell))) (.cols .cell .cell))
  (.cols .cell (.cols (.cols .cell .cell) (.cols (.cols .gone .cell) (.cols .cell .cell))))) (.rows (.cols .cell .cell) (.cols (.cols (.cols .cell
  .cell) .cell) (.cols .cell .cell)))) (.cols (.rows .cell .cell) (.rows (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell
  .cell) .cell))) .cell))) (.rows (.cols (.rows .cell .cell) .cell) (.cols (.rows (.cols (.cols .cell .cell) .cell) (.cols (.cols (.cols .cell .cell)
  (.cols .cell .cell)) (.cols (.cols (.cols .cell .gone) (.cols .cell .cell)) (.cols .cell .cell)))) (.rows (.cols (.cols .cell .cell) .cell) (.cols
  (.cols .cell .cell) .cell))))) (.cols (.rows (.cols .cell (.rows .cell (.cols .cell .cell))) (.cols (.rows .cell (.cols .cell .cell)) .cell)) (.rows
  .cell .cell))))) (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)) (.cols .cell .cell)))], [(315768, 992005745, 0), (315773,
  3103933562, 0), (315786, 3152019389, 0), (381316, 997514089, 0), (381318, 993078255, 0), (381323, 956027449, 0), (381926, 3198621927, 0), (446585,
  1041618294, 0), (512424, 3103696765, 0), (512426, 3130524896, 0)])]

theorem run7_10Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 7 33 11 7 7 198655 0 7 2 128 53247 54271 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (1, 4), (1, 5), (2, 5), (2, 6), (2, 7)] [(10, 1)] run7_10Hard run7_10Cuts 0 2 = true := by decide +kernel

theorem run7_10Table : hardAll true 71 0 run7_10Hard = true := by decide +kernel

theorem run7_10Codes : codes true 71 0 run7_10Cuts = true := by decide +kernel

def run7_11Hard : List Nat := []

def run7_11Cuts : Marks := [([(1, .cols (.cols (.cols .cell (.cols (.cols .cell (.rows .cell .cell)) (.cols (.rows .cell (.cols .cell .cell)) .cell))) (.cols (.cols (.cols .cell
  (.rows .cell .cell)) (.cols .cell (.rows .cell .cell))) (.cols (.cols (.rows (.cols .cell (.rows .cell .cell)) (.cols (.rows .cell .cell) .cell))
  (.rows (.cols (.rows .cell .cell) (.rows (.cols (.cols .cell (.cols .cell (.cols .cell .gone))) (.cols (.cols (.cols .cell .cell) .cell) .cell))
  .cell)) (.cols .cell (.rows (.cols .cell (.cols .cell .cell)) (.cols .cell .cell))))) (.cols (.rows (.cols (.rows (.cols (.cols .cell .cell) .cell)
  (.cols (.cols .cell (.cols (.cols .cell .cell) (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell))) (.rows (.cols .cell .cell) (.cols .cell
  .cell))) (.cols (.rows (.cols .cell (.cols .cell .cell)) .cell) (.rows (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell .cell)
  .cell)) (.cols .cell .cell)) (.cols .cell .cell)))) (.rows (.cols .cell (.rows .cell (.cols .cell .cell))) (.cols (.rows (.cols (.cols .cell .cell)
  .cell) (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)) (.cols .cell .cell))) (.rows (.cols .cell .cell) (.cols .cell
  .cell)))))))) (.cols (.cols (.cols (.cols (.rows .cell (.cols (.rows .cell (.cols .cell .cell)) .cell)) (.rows .cell (.cols (.rows .cell (.cols
  (.cols .cell .cell) .cell)) .cell))) .cell) (.cols .cell (.cols (.rows (.cols .cell .cell) .cell) .cell))) (.cols (.cols (.cols .cell .cell) .cell)
  .cell)))], [(577974, 3099068836, 0), (577976, 3130254436, 0), (578007, 3163403017, 0), (709074, 3110846315, 0), (774564, 1023208836, 0), (774592,
  1015393527, 0)])]

theorem run7_11Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 7 33 11 7 7 198655 0 7 2 128 53247 54271 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (1, 4), (1, 5), (2, 5), (2, 6), (2, 7)] [(10, 1)] run7_11Hard run7_11Cuts 2 3 = true := by decide +kernel

theorem run7_11Table : hardAll true 71 0 run7_11Hard = true := by decide +kernel

theorem run7_11Codes : codes true 71 0 run7_11Cuts = true := by decide +kernel

def run7_12Hard : List Nat := []

def run7_12Cuts : Marks := [([(1, .cols (.cols .cell (.cols .cell (.cols (.cols .cell (.rows (.cols .cell (.rows .cell .cell)) .cell)) (.cols (.rows (.cols .cell (.rows .cell
  .cell)) (.cols .cell (.rows .cell .cell))) (.rows (.cols (.rows (.cols .cell (.cols .cell (.cols .cell (.cols .gone .cell)))) .cell) (.rows (.cols
  (.cols (.cols .cell .cell) .cell) .cell) (.cols .cell (.cols (.cols .cell (.cols .cell .gone)) (.cols (.cols .cell .cell) (.cols .cell .cell))))))
  (.cols (.rows .cell (.cols .cell .cell)) (.rows .cell .cell))))))) (.cols (.cols (.cols (.cols (.rows (.cols (.rows (.cols .cell .cell) (.cols
  (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell)) (.rows .cell (.cols .cell .cell))) (.cols (.rows (.cols .cell (.cols (.cols (.cols .cell
  .cell) (.cols .cell .cell)) (.cols .cell .cell))) (.cols (.cols .cell (.cols .cell .cell)) .cell)) (.rows (.cols (.cols .cell .cell) .cell) (.cols
  (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols .cell .cell))) (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) .cell))))) (.rows
  (.cols .cell .cell) (.cols (.rows .cell (.cols .cell (.cols .cell .cell))) .cell))) (.cols (.rows .cell .cell) (.rows (.cols .cell (.rows .cell
  (.cols (.cols .cell (.cols .cell .cell)) .cell))) .cell))) (.cols (.cols .cell (.rows .cell (.cols .cell .cell))) (.cols .cell (.rows (.cols (.rows
  (.cols .cell .cell) .cell) .cell) .cell)))) (.cols (.cols .cell .cell) .cell)))], [(840159, 1005383290, 0), (840171, 980902513, 0), (840173,
  3101469691, 0), (840382, 3185858701, 0), (905278, 1046960190, 0), (905722, 956048249, 0), (971275, 3136232167, 0), (971464, 3184700018, 0),
  (1036820, 969470725, 0), (1036827, 3143176700, 0), (1036869, 3167843366, 0)])]

theorem run7_12Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 8 33 11 7 7 198655 0 7 2 128 53247 54271 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (1, 4), (1, 5), (2, 5), (2, 6), (2, 7), (2, 8)] [(10, 1)] run7_12Hard run7_12Cuts 3 4 = true := by decide +kernel

theorem run7_12Table : hardAll true 71 0 run7_12Hard = true := by decide +kernel

theorem run7_12Codes : codes true 71 0 run7_12Cuts = true := by decide +kernel

def run7_13Hard : List Nat := []

def run7_13Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.cols (.rows .cell .cell) .cell) .cell) .cell) (.cols .cell (.cols (.cols (.rows .cell .cell) .cell) (.cols (.rows
  .cell .cell) (.rows .cell .cell))))) (.cols (.cols (.cols (.cols (.rows (.cols (.rows .cell .cell) (.rows .cell .cell)) (.cols .cell (.rows .cell
  .cell))) (.rows (.cols (.rows (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell .gone)) (.cols (.cols .cell .cell) (.cols .cell .cell))) (.cols
  .cell (.cols .cell .cell))) (.cols .cell (.cols .cell (.cols .cell .cell)))) (.rows (.cols .cell .cell) (.cols (.cols (.cols (.cols .cell .cell)
  .cell) (.cols .cell .cell)) (.cols .cell .cell)))) (.cols (.rows .cell .cell) (.rows (.cols .cell (.cols .cell (.cols (.cols .cell .cell) (.cols
  .cell .cell)))) .cell)))) (.cols (.rows (.cols (.rows (.cols .cell .cell) (.cols .cell .cell)) (.rows .cell .cell)) (.cols (.rows (.cols (.cols
  (.cols .cell .cell) (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell)) (.cols (.cols .cell .cell) (.cols (.cols (.cols .cell .cell) (.cols
  .cell .cell)) (.cols .cell .cell)))) (.rows .cell (.cols (.cols .cell .cell) .cell)))) (.rows .cell (.cols .cell (.rows .cell .cell))))) (.cols
  (.cols (.rows .cell (.cols (.rows .cell (.cols (.cols .cell .cell) .cell)) .cell)) .cell) (.cols .cell .cell))) (.cols (.cols .cell .cell)
  .cell)))], [(1102370, 3101656760, 0), (1167910, 999810203, 0), (1167919, 3104310317, 0), (1167939, 3157262435, 0), (1233464, 989482204, 0),
  (1233466, 979265014, 0), (1233468, 3110047236, 0)])]

theorem run7_13Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 7 33 11 7 7 198655 0 7 2 128 53247 54271 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (1, 4), (1, 5), (2, 5), (2, 6), (2, 7)] [(10, 1)] run7_13Hard run7_13Cuts 4 5 = true := by decide +kernel

theorem run7_13Table : hardAll true 71 0 run7_13Hard = true := by decide +kernel

theorem run7_13Codes : codes true 71 0 run7_13Cuts = true := by decide +kernel

def run7_14Hard : List Nat := []

def run7_14Cuts : Marks := [([(1, .cols (.cols .cell (.cols (.cols .cell (.cols (.rows .cell .cell) .cell)) .cell)) (.cols (.cols (.cols (.cols .cell (.rows (.cols (.rows .cell
  .cell) (.rows .cell .cell)) .cell)) (.cols (.rows (.cols (.rows .cell .cell) (.rows (.cols (.cols .cell (.cols (.cols .cell .cell) (.cols .gone
  .cell))) (.cols (.cols .cell .cell) .cell)) (.cols .cell (.cols .cell (.cols .cell .cell))))) (.cols .cell (.rows .cell .cell))) (.rows (.cols
  (.rows (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell)) (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols
  .cell .cell) .cell)) (.cols (.cols .cell .cell) .cell))) (.rows (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols .cell .cell))) (.cols (.rows
  (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell .gone)))) .cell) (.rows (.cols (.cols (.cols (.cols .cell .cell)
  .cell) .cell) .cell) (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell (.cols .cell .gone)) (.cols (.cols .cell .cell)
  .cell)))))))) (.cols (.cols (.rows (.cols .cell .cell) (.cols (.rows (.cols .cell (.cols .cell .cell)) (.cols (.cols (.cols .cell .cell) .cell)
  .cell)) (.rows .cell .cell))) (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols (.rows .cell (.cols .cell .cell)) .cell))) (.cols .cell
  .cell))) (.cols (.cols (.cols .cell .cell) .cell) .cell)))], [(1364560, 992795289, 0), (1364565, 3084496655, 0), (1429710, 1045824033, 0), (1430124,
  3149429042, 0), (1430499, 3193517934, 0), (1495662, 3096501277, 0), (1561210, 952213305, 0), (1561211, 3119028524, 0)])]

theorem run7_14Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 8 33 11 7 7 198655 0 7 2 128 53247 54271 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (1, 4), (1, 5), (2, 5), (2, 6), (2, 7), (2, 8)] [(10, 1)] run7_14Hard run7_14Cuts 5 6 = true := by decide +kernel

theorem run7_14Table : hardAll true 71 0 run7_14Hard = true := by decide +kernel

theorem run7_14Codes : codes true 71 0 run7_14Cuts = true := by decide +kernel

def run7_15Hard : List Nat := []

def run7_15Cuts : Marks := [([(1, .cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell .cell))) (.cols (.cols (.cols (.cols .cell (.rows .cell .cell)) (.cols
  (.rows .cell (.cols .cell .cell)) (.rows (.cols .cell (.rows .cell .cell)) (.cols (.rows .cell .cell) .cell)))) (.cols (.cols (.rows (.cols (.rows
  (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) .cell)) (.cols .cell (.cols .cell
  .cell))) (.rows (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell (.cols (.cols .cell .cell) (.cols .cell .cell))) (.cols .cell .cell)))) (.cols
  (.rows .cell .cell) (.rows (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))) .cell))) (.rows (.cols (.rows .cell (.cols (.cols .cell
  .cell) .cell)) (.rows .cell (.cols .cell .cell))) (.cols (.rows (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)) (.cols .cell
  .cell)) (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell .cell) (.cols .cell .cell))))) (.rows (.cols .cell .cell) (.cols
  (.cols (.cols .cell .cell) (.cols .cell .cell)) .cell))))) (.cols (.rows (.cols .cell (.rows (.cols .cell .cell) .cell)) (.cols (.rows .cell .cell)
  .cell)) (.rows .cell (.cols .cell .cell))))) (.cols (.cols (.cols .cell (.rows (.cols .cell .cell) .cell)) .cell) (.cols (.cols .cell (.rows .cell
  (.cols .cell .cell))) .cell))))], [(1626758, 961572202, 0), (1626762, 3137308837, 0), (1626769, 3149606552, 0), (1626808, 3168478315, 0), (1692311,
  3139429676, 0), (1692371, 3171870725, 0), (1757857, 3132315025, 0), (1757858, 3136946696, 0), (1823380, 1011184400, 0), (1823402, 961214124, 0),
  (1823404, 3127402063, 0), (1823603, 3185663000, 0)])]

theorem run7_15Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 7 33 11 7 7 198655 0 7 2 128 53247 54271 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (1, 4), (1, 5), (2, 5), (2, 6), (2, 7)] [(10, 1)] run7_15Hard run7_15Cuts 6 7 = true := by decide +kernel

theorem run7_15Table : hardAll true 71 0 run7_15Hard = true := by decide +kernel

theorem run7_15Codes : codes true 71 0 run7_15Cuts = true := by decide +kernel

def run7_16Hard : List Nat := []

def run7_16Cuts : Marks := [([(1, .cols (.cols (.cols .cell .cell) .cell) (.cols (.cols (.cols .cell (.cols .cell (.rows (.cols .cell (.rows (.cols .cell .cell) .cell)) .cell)))
  (.cols (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) (.rows (.cols (.rows .cell .cell) (.rows (.cols (.cols (.cols (.cols .cell .cell)
  .cell) (.cols .cell (.cols .cell .gone))) (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell .cell))) (.cols .cell (.cols .cell
  (.cols .cell .cell))))) (.cols (.rows .cell .cell) (.rows .cell .cell)))) (.cols (.rows (.cols (.rows (.cols .cell .cell) (.cols (.cols (.cols .cell
  (.cols .cell .gone)) (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell))) (.rows .cell (.cols (.cols .cell .cell) .cell))) (.cols (.rows (.cols
  .cell (.cols .cell (.cols .cell (.cols .cell .cell)))) .cell) (.rows (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)) (.cols
  .cell .cell)) (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell (.cols .gone .cell)) (.cols .cell (.cols .cell .cell))))))) (.rows (.cols
  (.rows (.cols .cell .cell) .cell) .cell) (.cols (.rows .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.rows .cell .cell)))))) (.cols (.cols
  (.cols (.rows .cell (.cols (.rows .cell .cell) .cell)) .cell) (.cols .cell (.rows .cell .cell))) (.cols .cell (.cols .cell .cell)))))], [(1888510,
  1047253860, 0), (1888950, 951249692, 0), (1889004, 3169817906, 0), (1954498, 3097367247, 0), (1954752, 3188710165, 0), (2020047, 3126450008, 0),
  (2085593, 3070996672, 0)])]

theorem run7_16Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 8 33 11 7 7 198655 0 7 2 128 53247 54271 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (1, 4), (1, 5), (2, 5), (2, 6), (2, 7), (2, 8)] [(10, 1)] run7_16Hard run7_16Cuts 7 8 = true := by decide +kernel

theorem run7_16Table : hardAll true 71 0 run7_16Hard = true := by decide +kernel

theorem run7_16Codes : codes true 71 0 run7_16Cuts = true := by decide +kernel

def run7_17Hard : List Nat := []

def run7_17Cuts : Marks := [([(1, .cols .cell (.cols (.cols (.cols .cell (.cols (.rows .cell .cell) (.rows (.cols .cell (.rows (.cols .cell (.cols .cell .cell)) .cell)) .cell)))
  (.cols (.cols .cell (.rows (.cols .cell .cell) .cell)) (.cols (.rows (.cols (.rows .cell .cell) (.rows .cell .cell)) (.cols .cell .cell)) (.rows
  (.cols (.rows (.cols (.cols .cell (.cols (.cols .cell .cell) (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell)) (.cols .cell (.cols .cell
  .cell))) (.rows (.cols (.cols .cell .cell) .cell) (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell .cell)) (.cols (.cols
  (.cols .cell .cell) .cell) .cell)))) (.cols (.rows .cell .cell) (.rows (.cols .cell (.cols .cell (.cols (.cols .gone .cell) .cell))) .cell))))))
  (.cols (.cols (.cols (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols (.rows (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols
  (.cols .cell (.cols .cell (.cols .cell .gone))) (.cols (.cols (.cols .cell .cell) .cell) .cell))) (.rows .cell (.cols (.cols (.cols .cell .cell)
  .cell) .cell)))) (.rows (.cols .cell .cell) (.cols .cell (.rows .cell (.cols .cell .cell))))) (.cols (.rows .cell (.cols (.rows .cell (.cols (.cols
  (.cols (.cols .cell .cell) .cell) .cell) .cell)) .cell)) .cell)) (.cols (.cols .cell .cell) (.cols (.rows .cell (.cols .cell (.rows .cell .cell)))
  (.rows .cell (.cols .cell (.rows .cell (.cols .cell .cell)))))))))], [(2151141, 3114867550, 0), (2216651, 1017367596, 0), (2216688, 3105123355, 0),
  (2282235, 3071486750, 0), (2347782, 949998570, 0), (2347885, 3177749512, 0), (2347894, 3179095085, 0)])]

theorem run7_17Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 9 33 11 7 7 198655 0 7 2 128 53247 54271 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (1, 4), (1, 5), (2, 5), (2, 6), (2, 9)] [(10, 1)] run7_17Hard run7_17Cuts 8 9 = true := by decide +kernel

theorem run7_17Table : hardAll true 71 0 run7_17Hard = true := by decide +kernel

theorem run7_17Codes : codes true 71 0 run7_17Cuts = true := by decide +kernel

def run7_18Hard : List Nat := []

def run7_18Cuts : Marks := [([(1, .cols .cell (.cols (.cols (.cols .cell (.cols (.rows .cell (.cols .cell (.rows .cell (.cols .cell .cell)))) (.rows .cell .cell))) (.cols (.cols
  .cell (.rows .cell .cell)) (.cols .cell (.rows .cell (.cols .cell (.rows .cell (.cols .cell (.cols .cell (.cols .cell .cell))))))))) (.cols (.cols
  (.cols (.rows (.cols (.rows .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))) (.rows (.cols (.cols (.cols .cell (.cols .gone
  .cell)) (.cols (.cols .cell .cell) (.cols .cell .cell))) (.cols .cell .cell)) (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols
  .cell .gone) (.cols .cell .cell)))))) (.cols (.rows .cell .cell) (.rows .cell .cell))) (.rows (.cols (.rows (.cols .cell .cell) (.cols (.cols (.cols
  .cell .cell) .cell) .cell)) (.rows .cell (.cols .cell (.cols (.cols .cell .cell) .cell)))) (.cols (.rows (.cols .cell (.cols (.cols (.cols .gone
  .cell) (.cols .cell .cell)) .cell)) .cell) (.rows (.cols (.cols .cell .cell) .cell) (.cols (.cols (.cols .cell (.cols .cell .gone)) (.cols (.cols
  .cell .cell) .cell)) (.cols (.cols .cell .cell) .cell)))))) (.cols (.rows (.cols .cell .cell) (.cols (.rows .cell (.cols (.cols .cell (.cols .cell
  .cell)) (.cols .cell .cell))) (.rows .cell (.cols .cell .cell)))) (.rows .cell (.cols .cell (.rows .cell (.cols (.cols .cell .cell) .cell))))))
  (.cols (.cols (.rows (.cols .cell (.rows .cell (.cols (.cols .cell .cell) .cell))) .cell) .cell) .cell))))], [(2413329, 955168779, 0), (2413341,
  3151245538, 0), (2478615, 1041239623, 0), (2478848, 1014842467, 0), (2478876, 953886427, 0), (2544423, 944502704, 0), (2544464, 3166246679, 0),
  (2609969, 973245763, 0), (2609970, 3093291923, 0)])]

theorem run7_18Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 9 33 11 7 7 198655 0 7 2 128 53247 54271 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (1, 4), (1, 5), (2, 5), (2, 6), (2, 9)] [(10, 1)] run7_18Hard run7_18Cuts 9 10 = true := by decide +kernel

theorem run7_18Table : hardAll true 71 0 run7_18Hard = true := by decide +kernel

theorem run7_18Codes : codes true 71 0 run7_18Cuts = true := by decide +kernel

def run7_19Hard : List Nat := []

def run7_19Cuts : Marks := [([(1, .cols (.cols .cell .cell) (.cols (.cols (.cols .cell (.cols .cell (.rows .cell (.cols .cell (.rows .cell (.cols .cell .cell)))))) (.cols (.cols
  .cell .cell) .cell)) (.cols (.cols (.cols (.rows .cell .cell) (.rows (.cols (.rows .cell .cell) (.rows (.cols .cell (.cols (.cols .cell .cell)
  (.cols .cell (.cols .cell .cell)))) .cell)) (.cols .cell .cell))) (.cols (.rows (.cols (.rows (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols
  .cell (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)))) (.rows .cell (.cols (.cols .cell .cell) .cell))) (.cols (.rows (.cols .cell
  (.cols .cell .cell)) .cell) (.rows (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell .gone)) (.cols (.cols .cell .cell) .cell)) (.cols .cell
  (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell .cell) (.cols .cell .cell)))))))
  (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols (.rows (.cols .cell .cell) (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell
  (.cols (.cols .cell .cell) .cell)))) (.rows .cell (.cols .cell .cell)))))) (.cols (.cols (.rows .cell (.cols .cell .cell)) (.rows .cell (.cols
  (.rows .cell .cell) (.rows .cell .cell)))) (.cols .cell .cell)))))], [(2675515, 980211432, 0), (2675516, 968368854, 0), (2675517, 3109218176, 0),
  (2675518, 3125119738, 0), (2741066, 3133456595, 0), (2741134, 3173066048, 0), (2806610, 3097740442, 0), (2806667, 3171044213, 0), (2872002,
  1034772727, 0), (2872017, 1033680435, 0), (2872148, 999805399, 0), (2872166, 3148849728, 0)]),
  ([(1, .cols .cell (.cols (.cols .cell (.cols .cell (.cols .cell (.rows .cell .cell)))) (.cols (.cols (.cols (.rows .cell (.cols (.rows (.cols .cell
  .cell) .cell) .cell)) (.rows .cell .cell)) (.cols (.rows (.cols .cell (.rows .cell .cell)) (.cols (.rows (.cols (.cols .cell .cell) .cell) .cell)
  (.rows .cell .cell))) (.rows (.cols (.rows (.cols (.cols .cell .cell) (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell))) (.cols (.cols
  .cell .cell) (.cols .cell .cell))) (.rows (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell) (.cols (.cols (.cols .cell (.cols .gone
  .cell)) (.cols .cell .cell)) (.cols .cell (.cols .cell .cell))))) (.cols (.rows .cell .cell) (.rows (.cols .cell (.cols .cell (.cols (.cols .cell
  .cell) .cell))) .cell))))) (.cols (.cols (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols (.rows (.cols (.cols (.cols .cell .cell)
  .cell) .cell) (.cols (.cols .cell (.cols (.cols .cell .cell) (.cols .cell .cell))) (.cols (.cols (.cols .cell .cell) .cell) .cell))) (.rows .cell
  (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell)))) (.rows .cell (.cols .cell (.rows .cell .cell)))) (.cols (.rows .cell (.cols (.rows
  .cell (.cols (.cols .cell .cell) .cell)) .cell)) .cell)))))], [(2937702, 970947367, 0), (2937703, 3104312389, 0), (3003108, 1033841982, 0),
  (3003248, 975258644, 0), (3003249, 947161559, 0), (3003303, 3170300050, 0), (3068402, 1046083326, 0), (3068780, 1007437508, 0), (3134341, 966941908,
  0), (3134349, 3146278509, 0)])]

theorem run7_19Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 9 33 11 7 7 198655 0 7 2 128 53247 54271 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (1, 4), (1, 5), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9)] [(10, 1)] run7_19Hard run7_19Cuts 10 12 = true := by decide +kernel

theorem run7_19Table : hardAll true 71 0 run7_19Hard = true := by decide +kernel

theorem run7_19Codes : codes true 71 0 run7_19Cuts = true := by decide +kernel

def run7_20Hard : List Nat := []

def run7_20Cuts : Marks := [([(1, .cols (.cols .cell (.cols .cell (.cols (.cols .cell (.rows (.cols .cell .cell) .cell)) .cell))) (.cols (.cols .cell (.cols .cell (.cols (.rows
  .cell (.cols (.rows .cell (.cols .cell .cell)) .cell)) .cell))) (.cols (.cols .cell (.cols .cell (.rows (.cols .cell (.rows .cell .cell)) .cell)))
  (.cols (.cols (.rows (.cols (.rows (.cols .cell (.cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell)))) .cell) (.rows (.cols (.cols (.cols
  (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell (.cols .cell (.cols .cell .cell)))) (.cols .cell (.cols (.cols .cell
  (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell))))) (.cols (.rows .cell .cell) (.rows (.cols (.cols .cell (.cols .cell (.cols .cell .cell)))
  .cell) .cell))) (.rows (.cols (.rows (.cols .cell .cell) (.cols (.cols .cell .cell) .cell)) .cell) (.cols (.rows (.cols (.cols .cell (.cols (.cols
  .cell .cell) .cell)) (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols .cell (.cols .cell (.cols (.cols .cell .cell) (.cols .cell .cell)))))
  (.rows (.cols .cell .cell) (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell .cell))) (.cols .cell .cell)))))) (.cols (.rows
  (.cols .cell (.rows (.cols .cell .cell) (.cols (.cols .cell (.cols .cell .cell)) .cell))) (.cols .cell .cell)) .cell)))))], [(3199888, 3108171337,
  0), (3199890, 3131775357, 0), (3265404, 1015551996, 0), (3265428, 995203446, 0), (3265434, 3106626069, 0), (3330997, 3156184545, 0), (3396427,
  1029784837, 0), (3396526, 3111826441, 0)]),
  ([(1, .cols .cell (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols .cell (.rows .cell .cell))) (.cols (.cols (.rows .cell .cell) (.rows (.cols
  (.rows .cell .cell) (.rows (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell))) (.cols .cell (.cols .cell .cell)))) (.cols
  (.rows (.cols .cell .cell) .cell) (.rows .cell .cell)))) (.cols (.rows (.cols (.rows (.cols (.cols .cell .cell) .cell) (.cols (.cols (.cols .cell
  (.cols .gone .cell)) (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell))) (.rows (.cols .cell .cell) (.cols .cell .cell))) (.cols (.rows (.cols
  (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .gone .cell) .cell))) (.cols .cell (.cols
  .cell (.cols .cell .cell)))) (.rows (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols
  (.cols .cell .cell) .cell))))) (.rows (.cols .cell .cell) (.cols (.rows (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)) (.rows (.cols .cell
  .cell) .cell))))))))], [(3461992, 1026949873, 0), (3462064, 998802683, 0), (3462070, 978255887, 0), (3527615, 983544847, 0), (3527616, 975935088,
  0), (3527617, 951973367, 0), (3593163, 3098615240, 0), (3658707, 979004426, 0), (3658708, 965493630, 0)])]

theorem run7_20Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 9 33 11 7 7 198655 0 7 2 128 53247 54271 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (1, 4), (1, 5), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9)] [(10, 1)] run7_20Hard run7_20Cuts 12 14 = true := by decide +kernel

theorem run7_20Table : hardAll true 71 0 run7_20Hard = true := by decide +kernel

theorem run7_20Codes : codes true 71 0 run7_20Cuts = true := by decide +kernel

def run7_21Hard : List Nat := []

def run7_21Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.cols .cell (.rows .cell (.cols .cell .cell))) .cell) .cell) .cell) (.cols .cell (.cols (.cols (.cols (.rows (.cols
  (.rows (.cols .cell .cell) .cell) .cell) .cell) .cell) .cell) (.cols (.cols .cell (.rows (.cols .cell (.rows .cell .cell)) .cell)) (.cols (.rows
  (.cols .cell (.rows (.cols .cell (.cols .cell (.cols .cell (.cols .cell .gone)))) .cell)) (.cols (.rows .cell .cell) .cell)) (.rows (.cols (.rows
  (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)) .cell) (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols
  (.cols .cell .cell) .cell) (.cols .cell .cell)))) (.rows .cell (.cols (.cols .cell .cell) .cell))) (.cols (.rows .cell (.cols (.cols .cell .cell)
  .cell)) (.rows (.cols (.cols (.cols .cell (.cols .gone .cell)) (.cols .cell (.cols .cell .cell))) (.cols .cell .cell)) (.cols .cell (.cols (.cols
  .cell (.cols .cell .cell)) (.cols (.cols .cell .cell) (.cols .cell .cell))))))))))))], [(3724254, 931651955, 0), (3789800, 3113175167, 0), (3789807,
  3146462445, 0), (3855345, 3087484520, 0), (3920784, 1031127284, 0)]),
  ([(1, .cols .cell (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols (.cols (.rows .cell .cell) .cell) (.cols (.rows (.cols (.rows (.cols
  .cell (.cols .cell (.cols .cell (.cols .cell .cell)))) .cell) .cell) (.cols .cell (.rows .cell .cell))) (.rows (.cols (.rows .cell .cell) (.rows
  .cell .cell)) (.cols .cell (.rows (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))) .cell))))))))], [(3986234, 1038590263, 0), (4051945,
  1017584827, 0)])]

theorem run7_21Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 9 33 11 7 7 198655 0 7 2 128 53247 54271 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (1, 4), (1, 5), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9)] [(10, 1)] run7_21Hard run7_21Cuts 14 16 = true := by decide +kernel

theorem run7_21Table : hardAll true 71 0 run7_21Hard = true := by decide +kernel

theorem run7_21Codes : codes true 71 0 run7_21Cuts = true := by decide +kernel

def run7_22Hard : List Nat := []

def run7_22Cuts : Marks := [([(1, .cols (.cols (.cols .cell .cell) (.cols (.cols (.cols .cell .cell) .cell) .cell)) .cell)], [(251001, 3201956828, 0)]),
  ([(1, .cols (.cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell))) (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.rows .cell
  .cell))))))], [(382433, 3206565175, 0)]),
  ([(1, .cols (.cols .cell .cell) .cell)], [(645066, 3211349537, 0)]),
  ([(1, .cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell))], [(1037411, 3198616139, 0)]),
  ([(1, .cols (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols .cell .cell))], []),
  ([(1, .cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell))], []),
  ([(1, .cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell)], [(1824038, 3199784486, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) .cell)) .cell)], []),
  ([(1, .cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell .cell))], []),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) (.cols .cell (.cols .cell (.rows (.cols .cell .cell) .cell)))) (.cols .cell .cell)) (.cols .cell
  .cell))], [(2479647, 3202802060, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell (.cols (.rows .cell (.cols (.rows .cell .cell) .cell)) .cell)) .cell) .cell) (.cols .cell .cell))], []),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell .cell))) (.cols .cell (.cols .cell .cell)))], []),
  ([(1, .cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell))], [(3200178,
  3190442857, 0), (3265980, 3198412198, 0), (3331344, 3193417533, 0), (3396724, 3186108417, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols (.rows .cell (.cols .cell .cell)) (.rows .cell (.cols .cell .cell))) (.cols (.rows (.cols .cell .cell) .cell)
  (.rows .cell (.cols .cell .cell)))) .cell) (.cols (.cols .cell (.cols .cell (.rows .cell (.cols .cell (.rows (.cols .cell (.cols (.cols (.cols .cell
  .cell) .cell) .cell)) .cell))))) .cell)) (.cols .cell (.cols .cell (.cols .cell .cell))))], [])]

theorem run7_22Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 9 33 11 7 7 198655 0 7 2 128 54271 55295 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (1, 4), (1, 5), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9)] [(10, 1)] run7_22Hard run7_22Cuts 0 14 = true := by decide +kernel

theorem run7_22Table : hardAll true 71 0 run7_22Hard = true := by decide +kernel

theorem run7_22Codes : codes true 71 0 run7_22Cuts = true := by decide +kernel

def run7_23Hard : List Nat := []

def run7_23Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.cols (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols (.rows (.cols .cell .cell) (.cols (.cols (.cols
  .cell .cell) (.cols .cell .cell)) .cell)) .cell)) (.rows .cell (.cols (.rows .cell .cell) (.rows (.cols .cell .cell) .cell)))) (.cols (.rows .cell
  .cell) (.rows .cell (.cols .cell (.rows .cell (.cols .cell .cell)))))) (.cols (.cols .cell (.rows (.cols (.rows .cell .cell) .cell) .cell)) .cell))
  (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols (.cols (.cols .cell .cell) .cell) .cell))], [(3724837, 3199298315, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols (.rows (.cols (.rows (.cols (.cols .cell (.cols (.cols .cell .cell) (.cols .cell .cell))) (.cols (.cols .cell
  .cell) .cell)) (.cols .cell (.cols .cell (.cols (.cols .cell .cell) (.cols .gone .cell))))) (.rows (.cols (.cols .cell .cell) .cell) (.cols (.cols
  (.cols .cell .cell) .cell) (.cols .cell .cell)))) (.cols (.rows .cell .cell) (.rows (.cols (.cols .cell (.cols .cell (.cols .cell .gone))) (.cols
  (.cols (.cols .cell .cell) .cell) .cell)) (.cols .cell (.cols .cell .cell))))) (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols (.rows
  (.cols .cell .cell) (.cols (.cols (.cols (.cols .gone .cell) (.cols .cell .cell)) .cell) .cell)) (.rows .cell (.cols .cell .cell))))) (.cols (.rows
  .cell (.cols .cell .cell)) (.rows (.cols (.rows .cell .cell) .cell) .cell))) (.cols .cell .cell)) (.cols (.cols (.cols .cell .cell) .cell) .cell))
  (.cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell))))], [(3986440, 3139724933, 0), (3986732, 3190897457, 0), (4051981, 3099927972, 0),
  (4052583, 3199794116, 0), (4117526, 915783290, 0), (4117562, 3165196202, 0), (4117608, 3175172084, 0), (4183071, 948894815, 0)])]

theorem run7_23Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 8 33 11 7 7 198655 0 7 2 128 54271 55295 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (1, 4), (1, 5), (2, 5), (2, 6), (2, 7), (2, 8)] [(10, 1)] run7_23Hard run7_23Cuts 14 16 = true := by decide +kernel

theorem run7_23Table : hardAll true 71 0 run7_23Hard = true := by decide +kernel

theorem run7_23Codes : codes true 71 0 run7_23Cuts = true := by decide +kernel

end AsIf.Digamma
