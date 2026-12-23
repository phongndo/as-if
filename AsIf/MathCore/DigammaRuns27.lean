import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run8. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run8_9Hard : List Nat := []

def run8_9Cuts : Marks := [([(1, .cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols (.cols .cell .cell) .cell)))], []),
  ([], []),
  ([(1, .cols .cell .cell)], [(747796, 1059483450, 0), (747988, 1054976312, 0)]),
  ([], [(911597, 1060469699, 0), (911868, 1054053888, 0)]),
  ([(1, .cols .cell .cell)], []),
  ([], []),
  ([(1, .cols .cell .cell)], [(1796361, 1061498196, 0)]),
  ([(1, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([(1, .cols (.cols .cell (.cols (.cols (.cols .cell (.rows (.cols .cell .cell) .cell)) .cell) .cell)) .cell)], []),
  ([], [(3140018, 1060503265, 0)]),
  ([(1, .cols .cell (.cols .cell .cell))], [(3205343, 1064407581, 0), (3336667, 1060016932, 0)]),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([], [(3958836, 1066865077, 0)])]

theorem run8_9Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 9 33 11 7 7 231423 0 8 3 256 26623 27135 [(2, 3), (2, 4), (3, 4), (3,
  5), (3, 6), (3, 7), (3, 8), (3, 9)] [(9, 1)] run8_9Hard run8_9Cuts 0 16 = true := by decide +kernel

theorem run8_9Table : hardAll true 72 0 run8_9Hard = true := by decide +kernel

theorem run8_9Codes : codes true 72 0 run8_9Cuts = true := by decide +kernel

def run8_10Hard : List Nat := []

def run8_10Cuts : Marks := [([(1, .cols (.cols (.cols .cell (.cols (.cols .cell (.rows .cell .cell)) (.cols .cell .cell))) (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols
  .cell (.rows .cell (.cols (.rows .cell .cell) .cell))) (.cols (.rows (.cols .cell (.rows .cell (.cols .cell (.rows .cell .cell)))) (.cols .cell
  .cell)) (.rows (.cols .cell (.rows (.cols .cell .cell) (.cols .cell .cell))) (.cols (.rows (.cols .cell .cell) .cell) .cell)))))) (.cols (.cols
  (.cols (.cols (.rows (.cols (.rows (.cols (.rows .cell .cell) (.rows (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell .cell))) (.cols
  (.rows .cell (.cols .cell .cell)) (.rows .cell .cell))) (.rows (.cols (.rows (.cols .cell .cell) (.cols (.cols .gone .cell) .cell)) .cell) (.cols
  (.rows (.cols .cell (.cols .cell .gone)) .cell) (.rows (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell (.cols .gone .cell)))))) (.cols
  (.rows .cell (.cols .cell (.rows .cell (.cols .cell .cell)))) (.rows (.cols .cell (.rows (.cols .cell (.cols .cell .cell)) .cell)) .cell))) (.rows
  (.cols (.rows (.cols (.rows .cell (.cols .cell .cell)) (.rows (.cols .cell .cell) .cell)) (.cols (.rows (.cols .cell .cell) (.cols .cell .cell))
  .cell)) (.rows (.cols .cell (.rows (.cols .cell .cell) .cell)) (.cols .cell (.rows .cell (.cols .cell .cell))))) (.cols (.rows (.cols (.rows (.cols
  (.cols .cell .gone) (.cols .cell .cell)) (.cols .cell (.cols .cell .cell))) (.rows (.cols .cell .cell) (.cols (.cols .cell .cell) .cell))) (.cols
  (.rows .cell .cell) (.rows (.cols .cell .cell) .cell))) (.rows (.cols (.rows .cell .cell) .cell) (.cols (.rows (.cols (.cols .cell .cell) .cell)
  (.cols (.cols .cell .cell) (.cols .cell .cell))) (.rows .cell (.cols .cell (.cols .cell .cell)))))))) (.cols (.rows (.cols .cell .cell) (.cols
  (.rows .cell (.cols (.rows .cell .cell) .cell)) (.rows (.cols .cell (.rows (.cols .cell .cell) .cell)) .cell))) (.rows .cell (.cols (.rows (.cols
  (.rows .cell .cell) .cell) .cell) .cell)))) (.cols (.cols (.rows .cell .cell) .cell) (.cols .cell .cell))) (.cols (.cols (.cols (.rows (.cols .cell
  .cell) .cell) .cell) .cell) .cell)))], [(27386, 1011265272, 0), (60167, 3102524010, 0), (92933, 1003245022, 0), (92938, 934246725, 0), (93006,
  3182375984, 0), (93065, 3190116056, 0), (125703, 1006174755, 0), (125709, 957262840, 0), (125716, 3154951538, 0), (158480, 963899931, 0), (191251,
  966979341, 0), (224014, 1009355850, 0), (256793, 970460172, 0)])]

theorem run8_10Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 6 33 11 7 7 231423 0 8 3 256 27135 27647 [(0, 0), (0, 1), (0, 2), (1,
  2), (1, 3), (2, 3), (2, 4), (3, 4), (3, 5), (3, 6)] [(9, 1)] run8_10Hard run8_10Cuts 0 1 = true := by decide +kernel

theorem run8_10Table : hardAll true 72 0 run8_10Hard = true := by decide +kernel

theorem run8_10Codes : codes true 72 0 run8_10Cuts = true := by decide +kernel

def run8_11Hard : List Nat := []

def run8_11Cuts : Marks := [([(1, .cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.rows .cell .cell))))) (.cols (.cols (.cols (.cols (.rows (.cols .cell (.rows (.cols
  .cell (.rows .cell .cell)) .cell)) .cell) (.rows (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) (.rows (.cols (.rows .cell .cell) (.rows
  (.cols .cell (.cols .cell .cell)) (.cols .cell .cell))) .cell)) (.cols (.rows (.cols (.rows .cell .cell) .cell) .cell) (.rows .cell .cell)))) (.cols
  (.rows (.cols (.rows (.cols (.rows (.cols .cell .cell) (.cols (.cols .cell .cell) .cell)) (.rows (.cols .cell .cell) .cell)) (.cols (.rows (.cols
  .cell .cell) .cell) (.rows (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) (.cols .cell .cell))))) (.rows (.cols .cell (.rows .cell
  (.cols .cell .cell))) (.cols (.rows .cell (.cols (.cols .cell .cell) .cell)) .cell))) (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) (.rows
  (.cols (.rows (.cols (.cols .cell .cell) (.cols .cell .cell)) .cell) (.rows (.cols .cell .cell) (.cols (.cols .cell .cell) .cell))) (.cols .cell
  (.rows (.cols .cell (.cols .cell .gone)) .cell))))) (.rows (.cols (.rows .cell (.cols .cell .cell)) (.rows (.cols .cell (.rows .cell .cell)) .cell))
  (.cols (.rows (.cols (.rows .cell (.cols .cell (.cols .cell .cell))) (.rows .cell (.cols .cell .cell))) (.cols (.rows (.cols (.cols .cell .cell)
  .cell) (.cols .cell (.cols .gone .cell))) (.rows .cell (.cols .cell .cell)))) (.rows .cell (.cols .cell .cell)))))) (.cols (.cols (.rows (.cols
  .cell (.rows (.cols .cell (.rows (.cols .cell (.cols .cell .cell)) .cell)) .cell)) (.cols .cell .cell)) (.rows .cell (.cols (.rows .cell (.cols
  .cell .cell)) .cell))) (.cols .cell (.rows .cell .cell)))) (.cols (.cols .cell .cell) (.cols (.cols .cell (.rows (.cols .cell (.rows (.cols .cell
  (.rows (.cols .cell (.cols .cell .cell)) .cell)) .cell)) .cell)) .cell))))], [(289300, 1050813223, 0), (289565, 3126196339, 0), (322355, 3167377406,
  0), (355106, 971014218, 0), (355107, 3126365110, 0), (387877, 969968097, 0), (453550, 3190575815, 0), (486190, 961678632, 0), (518954, 1007813901,
  0), (518961, 953193884, 0)])]

theorem run8_11Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 7 33 11 7 7 231423 0 8 3 256 27135 27647 [(0, 0), (0, 1), (0, 2), (1,
  2), (1, 3), (2, 3), (2, 4), (3, 4), (3, 5), (3, 6), (3, 7)] [(9, 1)] run8_11Hard run8_11Cuts 1 2 = true := by decide +kernel

theorem run8_11Table : hardAll true 72 0 run8_11Hard = true := by decide +kernel

theorem run8_11Codes : codes true 72 0 run8_11Cuts = true := by decide +kernel

def run8_12Hard : List Nat := []

def run8_12Cuts : Marks := [([(1, .cols (.cols (.cols .cell (.cols .cell (.cols .cell (.rows .cell (.cols .cell (.rows .cell (.cols (.rows (.cols .cell .cell) .cell)
  .cell))))))) (.cols (.cols .cell (.cols .cell .cell)) .cell)) (.cols (.cols (.cols (.cols (.rows .cell .cell) (.rows .cell .cell)) (.cols (.rows
  (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) (.rows (.cols .cell (.rows .cell .cell)) .cell)) (.cols (.rows .cell .cell) (.rows .cell
  .cell))) (.rows (.cols (.rows (.cols (.rows .cell .cell) (.rows (.cols (.cols .cell .gone) (.cols .cell .cell)) .cell)) (.cols .cell (.rows .cell
  .cell))) (.rows (.cols (.rows (.cols .cell .cell) (.cols (.cols .gone .cell) .cell)) (.rows .cell (.cols .cell .cell))) (.cols (.rows (.cols .cell
  (.cols .cell .cell)) .cell) (.rows (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell .cell) (.cols .cell .cell)))))) (.cols (.rows .cell (.cols
  (.rows .cell (.cols .cell .cell)) .cell)) (.rows (.cols (.rows .cell .cell) (.rows .cell .cell)) .cell))))) (.cols (.cols (.rows (.cols (.rows
  (.cols .cell (.rows .cell (.cols .cell .cell))) (.cols (.rows .cell (.cols (.cols .cell .cell) .cell)) .cell)) (.rows (.cols .cell .cell) .cell))
  (.cols (.rows (.cols (.rows (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)) (.rows (.cols .cell .cell) (.cols (.cols .cell .cell) .cell)))
  (.cols (.rows .cell .cell) (.rows (.cols .cell (.cols .gone .cell)) .cell))) (.rows (.cols .cell .cell) (.cols (.rows (.cols .cell (.cols .cell
  .cell)) (.cols (.cols .cell .gone) (.cols .cell .cell))) (.rows .cell (.cols .cell .cell)))))) (.rows (.cols .cell (.rows .cell (.cols (.rows .cell
  .cell) .cell))) (.cols (.rows .cell (.cols .cell .cell)) (.rows .cell (.cols (.rows .cell (.cols .cell .cell)) .cell))))) (.cols (.rows .cell (.cols
  .cell .cell)) (.rows (.cols .cell .cell) .cell)))) (.cols (.cols (.cols (.rows .cell (.cols (.rows .cell .cell) .cell)) .cell) .cell) .cell)))],
  [(551732, 3080547868, 0), (551735, 3145297732, 0), (584503, 3105997794, 0), (617274, 3114332055, 0), (649841, 1048510343, 0), (650045, 3120165834,
  0), (650094, 3179352453, 0), (682816, 3123573072, 0), (715329, 1050673988, 0), (715587, 3127072814, 0), (748357, 960391724, 0), (781128, 3093569003,
  0)])]

theorem run8_12Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 6 33 11 7 7 231423 0 8 3 256 27135 27647 [(0, 0), (0, 1), (0, 2), (1,
  2), (1, 3), (2, 3), (2, 4), (3, 4), (3, 5), (3, 6)] [(9, 1)] run8_12Hard run8_12Cuts 2 3 = true := by decide +kernel

theorem run8_12Table : hardAll true 72 0 run8_12Hard = true := by decide +kernel

theorem run8_12Codes : codes true 72 0 run8_12Cuts = true := by decide +kernel

def run8_13Hard : List Nat := []

def run8_13Cuts : Marks := [([(1, .cols (.cols (.cols .cell .cell) (.cols (.cols (.cols .cell (.rows (.cols (.rows .cell .cell) .cell) .cell)) .cell) (.cols (.cols .cell (.rows
  .cell .cell)) .cell))) (.cols (.cols (.cols (.cols (.rows .cell .cell) .cell) (.cols (.rows (.cols .cell .cell) .cell) (.rows (.cols .cell (.rows
  (.cols .cell (.rows .cell .cell)) .cell)) .cell))) (.cols (.cols (.rows (.cols (.rows .cell .cell) (.rows (.cols (.rows (.cols .cell (.cols .cell
  .cell)) .cell) (.rows (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell (.cols .cell .cell)))) (.cols .cell (.rows .cell .cell)))) (.cols
  .cell (.rows .cell .cell))) (.rows (.cols (.rows (.cols (.rows (.cols .cell .cell) (.cols .cell .cell)) .cell) (.cols (.rows (.cols .cell (.cols
  .cell .cell)) .cell) (.rows (.cols .cell .cell) (.cols (.cols .gone .cell) .cell)))) (.rows (.cols .cell .cell) (.cols (.rows .cell (.cols .cell
  .cell)) (.rows .cell .cell)))) (.cols (.rows (.cols .cell (.rows (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell)))
  .cell) (.rows (.cols (.rows (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) (.cols .cell .cell))) (.rows .cell (.cols .cell .cell)))
  (.cols (.rows (.cols .cell (.cols .cell .cell)) .cell) (.rows (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell .gone)))))))) (.cols
  (.rows (.cols .cell .cell) (.cols (.rows (.cols .cell .cell) (.cols (.rows .cell (.cols (.cols .cell .cell) .cell)) .cell)) .cell)) (.rows .cell
  (.cols .cell .cell))))) (.cols (.cols (.cols .cell (.rows (.cols .cell .cell) .cell)) (.cols .cell .cell)) .cell)))], [(879440, 970466003, 0),
  (879442, 3138127432, 0), (912211, 954840411, 0), (944981, 982275869, 0), (944982, 3109531579, 0), (1010211, 1052907471, 0), (1043294, 937093307,
  0)])]

theorem run8_13Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 6 33 11 7 7 231423 0 8 3 256 27135 27647 [(0, 0), (0, 1), (0, 2), (1,
  2), (1, 3), (2, 3), (2, 4), (3, 4), (3, 5), (3, 6)] [(9, 1)] run8_13Hard run8_13Cuts 3 4 = true := by decide +kernel

theorem run8_13Table : hardAll true 72 0 run8_13Hard = true := by decide +kernel

theorem run8_13Codes : codes true 72 0 run8_13Cuts = true := by decide +kernel

def run8_14Hard : List Nat := [1239918]

def run8_14Cuts : Marks := [([(1, .cols (.cols (.cols .cell .cell) (.cols .cell (.cols .cell (.cols .cell (.rows (.cols (.rows .cell .cell) .cell) .cell))))) (.cols (.cols
  (.cols (.cols .cell (.rows (.cols .cell .cell) .cell)) .cell) (.cols (.cols (.rows (.cols .cell .cell) .cell) (.rows (.cols (.rows .cell .cell)
  (.rows (.cols .cell (.rows .cell .cell)) .cell)) (.cols .cell .cell))) (.cols (.rows (.cols (.rows (.cols (.rows (.cols .cell (.cols .cell .cell))
  .cell) (.rows (.cols .cell .cell) (.cols (.cols .cell .cell) (.cols .cell .cell)))) (.cols .cell (.rows (.cols .cell (.cols .cell .gone)) .cell)))
  (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols (.rows (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell .cell))) (.rows
  (.cols .cell (.cols .cell .cell)) (.cols .cell .cell))))) (.cols (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) .cell) (.rows (.cols (.rows
  .cell .cell) (.rows (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell (.cols .cell .gone)))) (.cols .cell (.rows .cell .cell))))) (.rows
  (.cols (.rows (.cols (.rows (.cols .cell .cell) (.cols (.cols .cell .cell) .cell)) .cell) (.cols .cell .cell)) (.rows .cell (.cols (.rows .cell
  .cell) .cell))) (.cols (.rows (.cols (.rows .cell (.cols (.cols .cell .cell) .cell)) .cell) (.cols (.rows (.cols .cell (.cols .cell .cell)) .cell)
  (.rows (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) (.cols .cell .cell))))) (.rows .cell (.cols (.rows (.cols (.cols .cell .cell)
  .cell) (.cols .cell .cell)) .cell))))))) (.cols (.cols (.cols (.rows .cell (.cols (.rows (.cols .cell .cell) .cell) .cell)) (.rows .cell (.cols
  .cell .cell))) (.cols .cell .cell)) (.cols .cell .cell))))], [(1076066, 3134614885, 0), (1108730, 1040709693, 0), (1108835, 973831097, 0), (1141606,
  956193362, 0), (1174371, 1005740601, 0), (1174389, 3162576615, 0), (1207178, 3173119430, 0), (1272688, 980120737, 0), (1305490, 3173183463, 0)])]

theorem run8_14Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 6 33 11 7 7 231423 0 8 3 256 27135 27647 [(0, 0), (0, 1), (0, 2), (1,
  2), (1, 3), (2, 3), (2, 4), (3, 4), (3, 5), (3, 6)] [(9, 1)] run8_14Hard run8_14Cuts 4 5 = true := by decide +kernel

theorem run8_14Table : hardAll true 72 0 run8_14Hard = true := by decide +kernel

theorem run8_14Codes : codes true 72 0 run8_14Cuts = true := by decide +kernel

def run8_15Hard : List Nat := []

def run8_15Cuts : Marks := [([(1, .cols (.cols .cell (.cols (.cols .cell (.cols (.rows .cell .cell) .cell)) .cell)) (.cols (.cols .cell (.cols (.cols (.rows .cell .cell) (.rows
  (.cols .cell (.rows .cell .cell)) .cell)) (.cols (.rows (.cols .cell (.rows (.cols (.rows (.cols .cell .cell) .cell) (.rows (.cols .cell .cell)
  .cell)) .cell)) .cell) (.rows (.cols (.rows (.cols (.rows .cell .cell) (.rows (.cols .cell (.cols .cell .gone)) .cell)) (.cols .cell (.rows (.cols
  .cell (.cols .cell .cell)) .cell))) (.rows (.cols (.rows (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols (.cols .cell .cell) (.cols .cell
  .cell))) (.rows .cell (.cols .cell .cell))) (.cols (.rows (.cols .cell (.cols .cell .cell)) .cell) (.rows (.cols (.cols .cell .cell) .cell) (.cols
  .cell (.cols .cell .cell)))))) (.cols (.rows .cell .cell) (.rows (.cols .cell (.rows .cell .cell)) .cell)))))) (.cols (.cols (.cols (.rows (.cols
  (.rows (.cols .cell .cell) (.cols (.rows .cell (.cols .cell .cell)) (.rows (.cols .cell .cell) .cell))) (.rows .cell (.cols .cell .cell))) (.cols
  (.rows (.cols (.rows (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell (.cols .cell .cell))) (.rows (.cols .cell .cell) (.cols (.cols
  .cell .cell) .cell))) (.cols (.rows .cell (.cols .cell (.cols .cell .cell))) (.rows (.cols .cell (.cols .cell .cell)) .cell))) (.rows (.cols .cell
  .cell) (.cols (.rows (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) (.cols .cell .cell))) (.rows .cell (.cols .cell .cell)))))) (.rows
  (.cols .cell .cell) (.cols (.rows (.cols .cell .cell) (.cols .cell .cell)) .cell))) (.cols (.rows .cell (.cols (.rows .cell (.cols .cell .cell))
  .cell)) (.rows .cell (.cols .cell .cell)))) (.cols (.cols (.rows (.cols .cell .cell) (.cols .cell .cell)) .cell) .cell))))], [(1338230, 3099357458,
  0), (1338272, 3177189956, 0), (1370981, 1020133994, 0), (1403728, 1029878117, 0), (1436547, 3152092908, 0), (1469310, 994059198, 0), (1469313,
  3128556071, 0), (1534772, 1037384909, 0), (1567616, 1009248378, 0), (1567623, 983126124, 0), (1567624, 3104265260, 0)])]

theorem run8_15Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 7 33 11 7 7 231423 0 8 3 256 27135 27647 [(0, 0), (0, 1), (0, 2), (1,
  2), (1, 3), (2, 3), (2, 4), (3, 4), (3, 5), (3, 6), (3, 7)] [(9, 1)] run8_15Hard run8_15Cuts 5 6 = true := by decide +kernel

theorem run8_15Table : hardAll true 72 0 run8_15Hard = true := by decide +kernel

theorem run8_15Codes : codes true 72 0 run8_15Cuts = true := by decide +kernel

def run8_16Hard : List Nat := []

def run8_16Cuts : Marks := [([(1, .cols (.cols .cell .cell) (.cols (.cols .cell (.cols .cell (.cols .cell (.rows (.cols .cell .cell) (.cols (.rows .cell .cell) .cell))))) (.cols
  (.cols (.cols (.rows (.cols (.rows (.cols (.rows .cell (.cols .cell (.cols .cell .cell))) .cell) (.cols (.rows .cell .cell) .cell)) (.rows (.cols
  (.rows (.cols .cell (.cols .cell .cell)) .cell) (.rows (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .gone .cell)))) (.cols .cell (.rows
  (.cols .cell .cell) .cell)))) (.cols .cell (.rows .cell .cell))) (.rows (.cols (.rows (.cols (.rows .cell (.cols (.cols .cell .cell) .cell)) (.rows
  (.cols .cell .cell) .cell)) (.cols (.rows (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell .gone))) (.rows (.cols .cell .cell) (.cols
  (.cols .cell .cell) (.cols .cell .cell))))) (.rows .cell (.cols .cell .cell))) (.cols (.rows (.cols (.rows .cell .cell) (.rows (.cols (.cols .cell
  .cell) (.cols .cell .cell)) .cell)) (.cols .cell (.rows .cell .cell))) (.rows (.cols (.rows (.cols .cell .cell) (.cols (.cols .cell .cell) .cell))
  .cell) (.cols (.rows (.cols .cell (.cols .cell .cell)) .cell) (.rows (.cols .cell .cell) (.cols (.cols .cell .cell) (.cols .cell .cell))))))))
  (.cols (.rows (.cols .cell (.rows .cell (.cols (.rows (.cols (.cols .cell .cell) .cell) .cell) .cell))) (.cols (.rows (.cols .cell .cell) (.cols
  (.rows (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)) .cell)) (.rows .cell (.cols .cell .cell)))) (.rows .cell (.cols .cell .cell)))) (.cols
  (.cols (.rows .cell (.cols .cell (.rows (.cols .cell .cell) .cell))) .cell) .cell))))], [(1633165, 3097940601, 0), (1665821, 1041605258, 0),
  (1698705, 983551958, 0), (1698706, 3098557178, 0), (1731284, 1048098428, 0), (1731499, 3169995928, 0), (1764244, 997673688, 0), (1764258,
  3161333408, 0), (1796709, 1053019761, 0), (1797021, 3147578673, 0), (1829785, 997226698, 0), (1829788, 3112475874, 0)])]

theorem run8_16Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 7 33 11 7 7 231423 0 8 3 256 27135 27647 [(0, 0), (0, 1), (0, 2), (1,
  2), (1, 3), (2, 3), (2, 4), (3, 4), (3, 5), (3, 6), (3, 7)] [(9, 1)] run8_16Hard run8_16Cuts 6 7 = true := by decide +kernel

theorem run8_16Table : hardAll true 72 0 run8_16Hard = true := by decide +kernel

theorem run8_16Codes : codes true 72 0 run8_16Cuts = true := by decide +kernel

def run8_17Hard : List Nat := [2026405]

def run8_17Cuts : Marks := [([(1, .cols (.cols .cell (.cols .cell .cell)) (.cols (.cols (.cols .cell (.cols .cell (.rows .cell .cell))) (.cols .cell (.cols .cell (.rows .cell
  .cell)))) (.cols (.cols (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) (.rows (.cols (.rows .cell .cell) (.rows (.cols (.rows .cell .cell)
  (.rows (.cols .cell .cell) (.cols (.cols .cell .cell) .cell))) (.cols .cell .cell))) (.cols .cell (.rows .cell .cell)))) (.cols (.rows (.cols (.rows
  (.cols (.rows (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) (.cols .cell .cell))) (.rows .cell (.cols .cell .cell))) (.cols (.rows
  .cell .cell) (.rows (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell .cell))))) (.rows (.cols .cell (.rows .cell (.cols .cell (.cols
  .cell .cell)))) (.cols (.rows (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)) .cell))) (.cols (.rows (.cols .cell (.rows .cell .cell)) (.cols
  .cell (.rows .cell (.cols (.cols .cell .cell) .cell)))) (.rows (.cols (.rows (.cols (.cols .cell .gone) (.cols .cell .cell)) (.cols .cell .cell))
  (.rows (.cols .cell .cell) (.cols (.cols .cell .cell) .cell))) (.cols (.rows .cell .cell) (.rows (.cols .cell (.cols .cell .cell)) .cell))))) (.rows
  (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) .cell) (.cols (.rows (.cols .cell (.rows .cell (.cols .cell .cell))) (.cols (.rows (.cols
  .cell .cell) (.cols (.cols .gone .cell) (.cols .cell .cell))) (.rows .cell (.cols .cell .cell)))) (.rows .cell (.cols .cell .cell)))))) (.cols
  (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols (.rows (.cols .cell .cell) .cell) .cell)))))], [(1862494, 1034573719, 0), (1862558,
  967518076, 0), (1928097, 993320620, 0), (1928113, 3163922891, 0), (1993640, 3101017217, 0), (2026410, 970598851, 0), (2059180, 980537321, 0),
  (2091800, 1044805211, 0), (2091812, 1043796680, 0), (2091951, 953332777, 0)])]

theorem run8_17Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 7 33 11 7 7 231423 0 8 3 256 27135 27647 [(0, 0), (0, 1), (0, 2), (1,
  2), (1, 3), (2, 3), (2, 4), (3, 4), (3, 5), (3, 6), (3, 7)] [(9, 1)] run8_17Hard run8_17Cuts 7 8 = true := by decide +kernel

theorem run8_17Table : hardAll true 72 0 run8_17Hard = true := by decide +kernel

theorem run8_17Codes : codes true 72 0 run8_17Cuts = true := by decide +kernel

def run8_18Hard : List Nat := []

def run8_18Cuts : Marks := [([(1, .cols (.cols .cell .cell) (.cols .cell (.cols (.cols (.cols (.rows (.cols (.rows (.cols (.rows (.cols .cell (.cols .cell .cell)) .cell) .cell)
  .cell) .cell) .cell) (.rows .cell (.cols .cell .cell))) (.cols (.rows (.cols (.rows .cell .cell) (.rows (.cols .cell .cell) .cell)) (.cols (.rows
  (.cols .cell (.rows .cell (.cols .cell .cell))) .cell) .cell)) (.rows (.cols (.rows (.cols (.rows (.cols .cell (.cols .cell .cell)) .cell) (.rows
  (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) (.cols .cell .cell)))) (.cols .cell (.rows (.cols .cell (.cols .cell .cell)) .cell)))
  (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols (.rows (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) (.cols .cell
  .cell))) (.rows .cell (.cols .cell .cell))))) (.cols (.rows (.cols .cell .cell) .cell) (.rows (.cols (.rows (.cols .cell .cell) .cell) (.rows (.cols
  (.cols .cell .cell) .cell) (.cols .cell (.cols .cell .cell)))) (.cols .cell (.rows .cell .cell))))))) (.cols (.cols (.rows (.cols (.rows .cell
  (.cols .cell .cell)) .cell) (.cols (.rows (.cols (.rows (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) .cell) (.cols (.rows (.cols (.cols
  .cell .cell) (.cols .cell .cell)) (.cols .cell (.cols .cell .cell))) (.rows .cell (.cols .cell .cell)))) (.rows .cell (.cols .cell (.rows .cell
  (.cols .cell (.cols .cell .cell))))))) (.rows .cell (.cols (.rows .cell (.cols (.rows .cell .cell) .cell)) .cell))) (.cols (.rows (.cols (.rows
  (.cols (.rows (.cols .cell .cell) .cell) .cell) .cell) (.rows (.cols .cell .cell) .cell)) (.cols .cell .cell)) .cell)))))], [(2157429, 1034406831,
  0), (2157492, 3112916056, 0), (2190262, 961136539, 0), (2255833, 3173278246, 0), (2288573, 959971442, 0), (2288584, 3161200781, 0), (2354149,
  3175128991, 0)])]

theorem run8_18Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 7 33 11 7 7 231423 0 8 3 256 27135 27647 [(0, 0), (0, 1), (0, 2), (1,
  2), (1, 3), (2, 3), (2, 4), (3, 4), (3, 7)] [(9, 1)] run8_18Hard run8_18Cuts 8 9 = true := by decide +kernel

theorem run8_18Table : hardAll true 72 0 run8_18Hard = true := by decide +kernel

theorem run8_18Codes : codes true 72 0 run8_18Cuts = true := by decide +kernel

def run8_19Hard : List Nat := []

def run8_19Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell (.rows .cell (.cols (.rows .cell .cell) .cell)))) .cell) .cell) (.cols (.cols .cell
  .cell) (.cols (.cols (.cols (.rows .cell .cell) .cell) (.cols (.rows .cell .cell) (.rows (.cols (.rows (.cols (.rows .cell (.cols .cell .cell))
  .cell) .cell) (.rows .cell .cell)) (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) .cell)))) (.cols (.cols (.rows (.cols (.rows (.cols (.rows
  .cell .cell) (.rows (.cols (.cols .cell .gone) (.cols .cell .cell)) .cell)) (.cols .cell (.rows .cell .cell))) (.rows (.cols (.rows (.cols .cell
  .cell) (.cols (.cols .cell .cell) .cell)) .cell) (.cols (.rows (.cols .cell (.cols .cell .cell)) .cell) (.rows (.cols .cell .cell) (.cols (.cols
  .cell .cell) .cell))))) (.cols (.rows .cell .cell) (.rows (.cols (.rows .cell .cell) (.rows (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols
  .cell .cell))) (.cols .cell (.rows .cell (.cols .cell (.cols .cell .cell))))))) (.rows (.cols (.rows .cell (.cols (.rows .cell .cell) .cell)) (.rows
  (.cols .cell .cell) .cell)) (.cols (.rows (.cols (.rows (.cols .cell .cell) (.cols (.cols .cell .cell) .cell)) (.rows (.cols .cell .cell) .cell))
  (.cols (.rows (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) (.rows (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) (.cols
  .cell .cell))))) (.rows (.cols .cell .cell) (.cols (.rows (.cols .cell .cell) (.cols .cell .cell)) .cell))))) (.cols (.rows (.cols .cell (.rows
  .cell .cell)) (.cols (.rows .cell (.cols .cell .cell)) .cell)) .cell)))))], [(2386884, 945179272, 0), (2419649, 1005018577, 0), (2517973,
  3157000260, 0)])]

theorem run8_19Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 7 33 11 7 7 231423 0 8 3 256 27135 27647 [(0, 0), (0, 1), (0, 2), (1,
  2), (1, 3), (2, 3), (2, 4), (3, 4), (3, 6), (3, 7)] [(9, 1)] run8_19Hard run8_19Cuts 9 10 = true := by decide +kernel

theorem run8_19Table : hardAll true 72 0 run8_19Hard = true := by decide +kernel

theorem run8_19Codes : codes true 72 0 run8_19Cuts = true := by decide +kernel

def run8_20Hard : List Nat := []

def run8_20Cuts : Marks := [([(1, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols (.cols .cell (.cols .cell (.cols (.rows .cell .cell) .cell))) (.cols (.cols (.cols
  .cell .cell) (.cols .cell (.rows .cell .cell))) (.cols (.cols (.rows (.cols .cell (.rows .cell .cell)) (.cols .cell (.rows (.cols (.rows .cell
  (.cols .cell (.cols .cell .cell))) .cell) .cell))) (.rows (.cols (.rows (.cols (.rows .cell (.cols .cell .cell)) (.rows (.cols (.cols .cell .cell)
  (.cols .cell .gone)) .cell)) .cell) (.rows (.cols (.rows (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell .cell))) (.rows .cell (.cols
  .cell .cell))) (.cols (.rows .cell .cell) (.rows (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell (.cols .cell .cell)))))) (.cols .cell
  (.rows (.cols .cell (.rows (.cols (.cols .cell .cell) .cell) .cell)) .cell)))) (.cols (.rows (.cols (.rows (.cols .cell .cell) (.cols (.rows (.cols
  .cell .cell) (.cols .cell .cell)) .cell)) (.rows .cell (.cols .cell .cell))) (.cols (.rows (.cols (.rows (.cols (.cols .cell .cell) .cell) (.cols
  .cell (.cols .gone .cell))) (.rows (.cols .cell .cell) (.cols (.cols .cell .cell) .cell))) (.cols (.rows .cell .cell) (.rows (.cols (.cols .cell
  .cell) .cell) (.cols (.cols .cell .cell) (.cols .cell .cell))))) (.rows (.cols .cell .cell) (.cols (.rows .cell (.cols .cell .cell)) .cell))))
  (.rows .cell (.cols .cell .cell)))))))], [(2649046, 952608201, 0), (2649047, 3131215448, 0), (2649048, 3140014973, 0), (2649051, 3151483937, 0),
  (2681783, 1026891446, 0), (2714477, 1041438048, 0), (2747184, 1046848301, 0), (2747298, 1033844618, 0), (2747318, 1028827977, 0), (2747357,
  3117834138, 0), (2747358, 3135574097, 0), (2780127, 3105905123, 0), (2780128, 3133383593, 0), (2812897, 952243811, 0), (2845662, 1004949114, 0),
  (2845663, 1002073182, 0), (2845667, 967556722, 0), (2878433, 1002563784, 0)])]

theorem run8_20Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 7 33 11 7 7 231423 0 8 3 256 27135 27647 [(0, 0), (0, 1), (0, 2), (1,
  2), (1, 3), (2, 3), (2, 4), (3, 4), (3, 5), (3, 6), (3, 7)] [(9, 1)] run8_20Hard run8_20Cuts 10 11 = true := by decide +kernel

theorem run8_20Table : hardAll true 72 0 run8_20Hard = true := by decide +kernel

theorem run8_20Codes : codes true 72 0 run8_20Cuts = true := by decide +kernel

def run8_21Hard : List Nat := [3009518]

def run8_21Cuts : Marks := [([(1, .cols .cell (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols (.cols (.rows .cell (.cols .cell (.rows .cell .cell))) (.rows
  (.cols (.rows .cell (.cols (.rows .cell (.cols (.cols .cell .cell) .cell)) .cell)) .cell) (.cols (.rows (.cols .cell (.rows (.cols .cell .cell)
  .cell)) .cell) .cell))) .cell) (.cols (.cols (.rows .cell .cell) (.rows .cell .cell)) (.cols (.rows (.cols (.rows (.cols .cell (.rows .cell .cell))
  .cell) (.rows (.cols (.rows (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) (.cols .cell .cell))) (.rows .cell (.cols (.cols .cell
  .cell) (.cols .cell .cell)))) (.cols (.rows .cell .cell) (.rows (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell (.cols .cell
  .gone)))))) (.cols (.rows (.cols .cell .cell) .cell) (.rows (.cols .cell (.rows .cell .cell)) .cell))) (.rows (.cols (.rows (.cols .cell .cell)
  (.cols (.rows (.cols .cell .cell) (.cols (.cols .cell .cell) .cell)) (.rows .cell .cell))) (.rows .cell (.cols .cell .cell))) (.cols (.rows (.cols
  (.rows (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell .cell)) (.rows (.cols .cell .cell) (.cols (.cols .cell .cell) .cell))) (.cols
  (.rows .cell .cell) (.rows (.cols (.cols .cell .cell) (.cols .cell .cell)) .cell))) (.rows (.cols .cell .cell) (.cols (.rows (.cols .cell .cell)
  (.cols (.cols .cell .cell) .cell)) .cell)))))))))], [(2943978, 3116635614, 0), (2976748, 3107851099, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell (.cols (.cols .cell (.rows (.cols .cell .cell) .cell)) .cell)) (.cols .cell (.cols
  .cell (.cols (.rows (.cols (.rows .cell (.cols .cell .cell)) (.rows .cell .cell)) (.cols .cell (.rows (.cols (.rows .cell .cell) .cell) .cell)))
  (.rows (.cols (.rows (.cols .cell (.rows .cell (.cols .cell .cell))) .cell) (.rows (.cols (.rows (.cols .cell (.cols .cell .cell)) (.cols .cell
  (.cols .cell .cell))) (.rows (.cols .cell .cell) (.cols (.cols .cell .cell) .cell))) (.cols (.rows .cell .cell) (.rows (.cols .cell (.cols .cell
  .cell)) (.cols .cell (.cols .cell .cell)))))) (.cols .cell (.rows .cell (.cols .cell (.rows (.cols .cell .cell) .cell))))))))))], [(3173085,
  1052430263, 0), (3206139, 3119865269, 0), (3206141, 3142586440, 0), (3238909, 3116039565, 0), (3369816, 1047088099, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols (.cols (.cols .cell (.rows .cell .cell)) .cell) (.cols (.cols (.rows .cell .cell) (.rows .cell (.cols .cell
  .cell))) (.cols .cell (.rows (.cols .cell (.rows (.cols .cell .cell) .cell)) .cell))))))], [(3467986, 1053725603, 0), (3533733, 1041324895, 0),
  (3566241, 1055992845, 0), (3664878, 1030007832, 0)])]

theorem run8_21Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 8 33 11 7 7 231423 0 8 3 256 27135 27647 [(0, 0), (0, 1), (0, 2), (1,
  2), (1, 3), (2, 3), (2, 4), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)] [(9, 1)] run8_21Hard run8_21Cuts 11 14 = true := by decide +kernel

theorem run8_21Table : hardAll true 72 0 run8_21Hard = true := by decide +kernel

theorem run8_21Codes : codes true 72 0 run8_21Cuts = true := by decide +kernel

def run8_22Hard : List Nat := []

def run8_22Cuts : Marks := [([(1, .cols .cell (.cols (.cols .cell .cell) (.cols .cell (.cols (.cols .cell .cell) (.cols (.rows (.cols .cell (.rows .cell (.cols .cell .cell)))
  .cell) (.rows (.cols .cell (.rows .cell (.cols .cell .cell))) .cell))))))], []),
  ([(1, .cols .cell (.cols .cell (.cols (.cols .cell .cell) (.cols (.cols (.rows (.cols .cell .cell) .cell) .cell) (.cols (.cols .cell (.rows .cell
  .cell)) .cell)))))], [(4156358, 1041813275, 0)])]

theorem run8_22Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 8 33 11 7 7 231423 0 8 3 256 27135 27647 [(1, 2), (1, 3), (2, 3), (2,
  4), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)] [(9, 1)] run8_22Hard run8_22Cuts 14 16 = true := by decide +kernel

theorem run8_22Table : hardAll true 72 0 run8_22Hard = true := by decide +kernel

theorem run8_22Codes : codes true 72 0 run8_22Cuts = true := by decide +kernel

def run8_23Hard : List Nat := []

def run8_23Cuts : Marks := [([(1, .cols (.cols (.cols .cell .cell) .cell) .cell)], []),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols (.cols .cell .cell) .cell))) (.cols .cell (.cols .cell (.cols .cell (.cols
  .cell (.rows .cell (.cols (.rows .cell (.cols .cell .cell)) .cell)))))))], [(486524, 3202636657, 0), (486532, 3203017831, 0)]),
  ([(1, .cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell))], []),
  ([(1, .cols (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell)) (.cols .cell (.cols .cell .cell)))], []),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols .cell .cell))], []),
  ([(1, .cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols (.cols .cell .cell) (.cols (.cols .cell (.rows (.cols .cell (.rows .cell
  .cell)) .cell)) .cell))) (.cols (.cols .cell .cell) .cell))], [(1338504, 3200138579, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols (.rows .cell (.cols (.rows .cell (.cols .cell .cell)) .cell)) .cell) .cell) .cell) (.cols .cell .cell)) (.cols
  .cell (.cols .cell .cell)))], [(1600578, 3195830972, 0), (1731951, 3207396807, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)) (.cols .cell (.cols (.cols (.cols (.rows (.cols (.rows (.cols .cell .cell)
  .cell) .cell) .cell) .cell) .cell) .cell)))], []),
  ([(1, .cols (.cols (.cols (.cols .cell (.cols (.rows .cell (.cols (.rows .cell (.cols (.rows .cell (.cols (.cols .cell .cell) .cell)) .cell)) .cell))
  .cell)) (.cols (.cols .cell (.rows .cell .cell)) .cell)) (.cols .cell .cell)) (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)))],
  [(2124958, 3198589685, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols (.rows (.cols .cell .cell) .cell) .cell) .cell) (.cols .cell .cell)) (.cols .cell .cell)) (.cols (.cols .cell
  .cell) .cell))], []),
  ([(1, .cols (.cols (.cols (.cols (.cols (.rows (.cols .cell .cell) (.cols .cell .cell)) (.rows .cell (.cols .cell (.rows .cell .cell)))) .cell) (.cols
  .cell (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols .cell .cell))) (.cols .cell .cell))], []),
  ([(1, .cols (.cols (.cols (.cols (.cols (.rows (.cols (.rows .cell .cell) .cell) (.cols (.rows .cell (.cols .cell .cell)) .cell)) .cell) (.cols .cell
  (.rows (.cols .cell .cell) .cell))) (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell .cell))], [(3042327, 3176665661, 0), (3140630,
  3174003533, 0)])]

theorem run8_23Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 8 33 11 7 7 231423 0 8 3 256 27647 28159 [(0, 0), (0, 1), (0, 2), (1,
  2), (1, 3), (2, 3), (2, 4), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)] [(9, 1)] run8_23Hard run8_23Cuts 0 12 = true := by decide +kernel

theorem run8_23Table : hardAll true 72 0 run8_23Hard = true := by decide +kernel

theorem run8_23Codes : codes true 72 0 run8_23Cuts = true := by decide +kernel

def run8_24Hard : List Nat := [3599379]

def run8_24Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.cols (.rows (.cols (.rows (.cols .cell .cell) (.cols (.rows (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell
  .cell) .cell)) .cell)) (.rows .cell (.cols (.rows .cell (.cols .cell .cell)) .cell))) (.cols (.rows (.cols (.rows (.cols (.cols .cell .cell) (.cols
  .cell .cell)) .cell) (.rows (.cols .cell .cell) (.cols (.cols .gone .cell) .cell))) (.cols .cell (.rows (.cols .cell (.cols .gone .cell)) (.cols
  .cell .cell)))) (.rows (.cols .cell .cell) (.cols (.rows (.cols .cell .cell) (.cols (.cols .gone .cell) .cell)) .cell)))) (.rows (.cols .cell .cell)
  (.cols (.rows .cell (.cols (.rows .cell (.cols .cell .cell)) .cell)) (.rows .cell .cell)))) (.cols (.rows .cell (.cols .cell .cell)) .cell)) (.cols
  .cell .cell)) (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell .cell) .cell))], [(3271723, 3178703520, 0), (3304449, 3106633003, 0), (3304510,
  3182139295, 0), (3337219, 3098227225, 0), (3337220, 3132920340, 0), (3369989, 3072273049, 0), (3402759, 945693695, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols (.rows (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) (.rows (.cols (.rows (.cols (.cols .cell .cell)
  (.cols .gone .cell)) .cell) (.rows (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) (.cols .cell .cell)))) (.cols (.rows .cell .cell)
  (.rows (.cols .cell (.cols .cell .cell)) .cell)))) (.cols (.rows .cell (.cols (.rows .cell (.cols .cell (.cols .cell .cell))) .cell)) (.rows (.cols
  .cell (.rows .cell .cell)) .cell))) (.rows (.cols (.rows (.cols .cell .cell) (.cols (.rows (.cols .cell .cell) (.cols (.cols .cell .cell) .cell))
  (.rows .cell .cell))) (.rows .cell (.cols .cell .cell))) (.cols (.rows (.cols (.rows (.cols (.cols .cell .cell) (.cols .cell .cell)) .cell) (.rows
  (.cols .cell .cell) (.cols (.cols .cell .cell) .cell))) (.cols .cell (.cols (.rows (.cols .cell .cell) .cell) (.rows (.cols .cell .cell) (.cols
  .cell .cell))))) (.rows (.cols .cell .cell) (.cols (.cols (.rows .cell (.cols .cell .cell)) (.rows .cell (.cols .cell .cell))) (.cols .cell
  .cell)))))) (.cols (.rows (.cols .cell .cell) (.cols (.rows (.cols .cell .cell) (.cols (.cols .cell (.rows (.cols .cell .cell) .cell)) .cell))
  .cell)) (.rows .cell (.cols .cell (.cols .cell (.rows .cell .cell)))))) (.cols (.cols (.rows .cell (.cols .cell (.cols .cell .cell))) (.rows .cell
  (.cols .cell .cell))) .cell)) (.cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell)))) (.cols (.cols .cell .cell) .cell))], [(3435529,
  954059182, 0), (3468299, 958147499, 0), (3501287, 3198033689, 0), (3632145, 1002054604, 0), (3664919, 962227417, 0)])]

theorem run8_24Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 7 33 11 7 7 231423 0 8 3 256 27647 28159 [(0, 0), (0, 1), (0, 2), (1,
  1), (1, 2), (1, 3), (2, 2), (2, 3), (2, 4), (3, 4), (3, 5), (3, 6), (3, 7)] [(9, 1)] run8_24Hard run8_24Cuts 12 14 = true := by decide +kernel

theorem run8_24Table : hardAll true 72 0 run8_24Hard = true := by decide +kernel

theorem run8_24Codes : codes true 72 0 run8_24Cuts = true := by decide +kernel

end AsIf.Digamma
