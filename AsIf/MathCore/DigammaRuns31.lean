import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run9. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run9_7Hard : List Nat := []

def run9_7Cuts : Marks := [([], []),
  ([], [(419608, 1084537228, 1)]),
  ([], []),
  ([], []),
  ([], [(1156255, 1085576473, 2)]),
  ([], []),
  ([], [(1812273, 1084808993, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run9_7Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 9 33 10 7 8 246271 0 9 4 512 8191 10751 [(4, 9)] [(9, 5)] run9_7Hard
  run9_7Cuts 0 16 = true := by decide +kernel

theorem run9_7Table : hardAll true 73 0 run9_7Hard = true := by decide +kernel

theorem run9_7Codes : codes true 73 0 run9_7Cuts = true := by decide +kernel

def run9_8Hard : List Nat := []

def run9_8Cuts : Marks := [([], [(258330, 1076965014, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1322929, 1079352880, 2)]),
  ([(7, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(4008945, 1083270255, 6)])]

theorem run9_8Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 9 33 10 7 8 246271 0 9 4 512 10751 12799 [(4, 8), (4, 9)] [(9, 1), (8,
  6)] run9_8Hard run9_8Cuts 0 16 = true := by decide +kernel

theorem run9_8Table : hardAll true 73 0 run9_8Hard = true := by decide +kernel

theorem run9_8Codes : codes true 73 0 run9_8Cuts = true := by decide +kernel

def run9_9Hard : List Nat := [1144252]

def run9_9Cuts : Marks := [([(1, .cols .cell (.cols .cell .cell)), (2, .cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.rows (.cols .cell (.rows (.cols .cell
  (.rows .cell .cell)) .cell)) .cell))))))], []),
  ([], [(406966, 1058718699, 0)]),
  ([], []),
  ([(3, .cols .cell (.cols (.cols .cell .cell) .cell))], [(898399, 1063275904, 0)]),
  ([(1, .cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) .cell))], []),
  ([(1, .cols .cell (.cols .cell .cell))], [(1324424, 1062336424, 0), (1406041, 1069666047, 1)]),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols (.cols .cell (.cols (.cols .cell (.cols (.rows (.cols .cell (.rows (.cols (.rows .cell .cell) .cell) .cell)) .cell) .cell)) .cell))
  .cell)], []),
  ([], [(2110876, 1062799362, 0)]),
  ([(1, .cols .cell (.cols .cell .cell))], [(2389175, 1068799761, 1), (2470860, 1072865321, 2), (2536952, 1059437955, 0)]),
  ([(1, .cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell))], []),
  ([], []),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) .cell), (2, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], []),
  ([], [(3879871, 1073917842, 2)]),
  ([(1, .cols .cell .cell), (3, .cols .cell (.cols .cell .cell))], [])]

theorem run9_9Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 8 33 10 7 8 246271 0 9 4 512 12799 13823 [(1, 1), (2, 1), (2, 2), (3,
  2), (3, 3), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8)] [(8, 4)] run9_9Hard run9_9Cuts 0 16 = true := by decide +kernel

theorem run9_9Table : hardAll true 73 0 run9_9Hard = true := by decide +kernel

theorem run9_9Codes : codes true 73 0 run9_9Cuts = true := by decide +kernel

def run9_10Hard : List Nat := []

def run9_10Cuts : Marks := [([(1, .cols .cell (.cols .cell (.cols (.cols (.rows .cell (.cols (.rows (.cols .cell .cell) .cell) .cell)) .cell) (.cols (.rows .cell .cell) (.rows
  (.cols (.rows .cell .cell) (.rows (.cols .cell (.rows .cell .cell)) (.cols .cell (.rows (.cols (.rows .cell .cell) .cell) .cell)))) (.cols .cell
  .cell))))))], [(63099, 1017577641, 0)]),
  ([(1, .cols (.cols (.cols .cell .cell) .cell) (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell (.rows .cell (.cols .cell (.rows
  .cell (.cols (.rows .cell .cell) .cell))))))))], [(341595, 1041638999, 0), (489078, 1034728351, 0)]),
  ([(1, .cols (.cols .cell .cell) (.cols .cell (.cols .cell (.cols .cell (.rows .cell .cell)))))], [(587303, 1050997784, 0), (603710, 1048888737, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols .cell (.cols (.cols .cell (.rows .cell .cell)) .cell)))], []),
  ([(1, .cols .cell (.cols (.cols (.cols .cell (.rows .cell .cell)) .cell) (.cols .cell .cell)))], [(1111600, 1052056082, 0)]),
  ([(1, .cols .cell (.cols (.cols .cell .cell) .cell))], []),
  ([(1, .cols .cell (.cols (.cols .cell (.cols .cell (.rows .cell .cell))) .cell))], []),
  ([(1, .cols .cell (.cols .cell (.cols (.cols (.rows .cell .cell) .cell) .cell)))], [(1930876, 1046355120, 0), (2029095, 1055991888, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], []),
  ([], [(2569779, 1056560652, 0)]),
  ([], [(2668055, 1058220360, 0), (2766406, 1055350874, 0)]),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([], [(3192412, 1054484258, 0)]),
  ([(1, .cols .cell (.cols (.cols (.cols (.cols .cell (.rows (.cols .cell (.rows .cell .cell)) .cell)) .cell) .cell) .cell))], []),
  ([], []),
  ([], [])]

theorem run9_10Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 7 33 10 7 8 246271 0 9 4 512 13823 13951 [(0, 0), (1, 0), (1, 1), (2,
  1), (2, 2), (3, 1), (3, 2), (3, 3), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7)] [(7, 1)] run9_10Hard run9_10Cuts 0 16 = true :=
  by decide +kernel

theorem run9_10Table : hardAll true 73 0 run9_10Hard = true := by decide +kernel

theorem run9_10Codes : codes true 73 0 run9_10Cuts = true := by decide +kernel

def run9_11Hard : List Nat := []

def run9_11Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.rows (.cols (.rows (.cols (.rows (.cols (.rows .cell .cell) (.rows .cell .cell)) .cell) (.rows (.cols .cell .cell)
  (.cols (.rows .cell .cell) (.rows .cell .cell)))) (.cols (.rows .cell .cell) (.rows (.cols .cell (.rows .cell .cell)) .cell))) (.rows (.cols (.rows
  .cell (.cols .cell .cell)) .cell) (.cols (.rows (.cols (.rows .cell .cell) .cell) (.cols (.rows .cell .cell) (.rows .cell .cell))) (.rows (.cols
  .cell .cell) (.cols .cell .cell))))) (.cols (.rows .cell .cell) (.rows (.cols (.rows .cell .cell) (.rows (.cols (.rows .cell .cell) (.rows .cell
  .cell)) (.cols .cell (.rows .cell .cell)))) (.cols .cell (.rows .cell .cell))))) (.rows (.cols (.rows .cell (.cols .cell .cell)) (.rows .cell (.cols
  .cell .cell))) (.cols (.rows (.cols (.rows .cell (.cols (.rows .cell .gone) .cell)) .cell) (.cols (.rows (.cols (.rows .cell .cell) (.rows .cell
  .cell)) .cell) (.rows (.cols (.rows .cell .cell) .cell) (.cols (.rows .cell .cell) (.rows .cell .cell))))) (.rows .cell (.cols .cell .cell)))))
  (.cols (.rows .cell (.cols .cell .cell)) .cell)) (.cols .cell (.cols (.rows .cell (.cols (.rows (.cols .cell (.rows .cell (.cols .cell .cell)))
  .cell) .cell)) .cell))) (.cols .cell .cell))], [(30447, 3199206460, 0), (95880, 3161329636, 0), (161411, 1006961724, 0), (194183, 3083743012, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.rows (.cols .cell (.rows (.cols .cell (.rows .cell .cell)) .cell)) .cell) (.rows (.cols (.rows (.cols (.rows .cell
  (.cols .cell .cell)) (.rows (.cols .cell (.rows .cell .cell)) .cell)) (.cols .cell .cell)) (.rows (.cols (.rows (.cols .cell (.rows .cell .cell))
  (.cols (.rows .cell .cell) (.rows .cell .gone))) (.rows .cell (.cols .cell .cell))) (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) (.rows
  (.cols (.rows .cell .cell) .cell) (.cols .cell (.rows .cell .cell)))))) (.cols .cell (.rows (.cols (.rows .cell .cell) (.rows (.cols .cell .cell)
  .cell)) .cell)))) (.cols (.rows (.cols (.rows (.cols .cell .cell) (.cols (.rows .cell (.cols .cell .cell)) .cell)) .cell) (.cols (.rows (.cols
  (.rows (.cols (.rows .cell .cell) (.rows .cell .cell)) (.cols (.rows .cell .cell) (.rows .cell .cell))) (.rows (.cols .cell .cell) (.cols (.rows
  .cell .gone) .cell))) (.cols (.rows .cell (.cols .cell .cell)) (.rows (.cols (.rows .cell .cell) (.rows .cell .cell)) (.cols .cell (.rows .cell
  .cell))))) (.rows (.cols .cell .cell) (.cols (.rows (.cols (.rows .cell .cell) .cell) (.cols (.rows .cell .cell) .cell)) (.rows .cell (.cols .cell
  .cell)))))) (.rows (.cols .cell .cell) (.cols (.rows .cell .cell) .cell)))) (.cols (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols .cell
  .cell))) (.cols .cell .cell))], [(325260, 954584963, 0), (341683, 3186607787, 0), (439974, 3179725764, 0), (456337, 3089542781, 0), (489109,
  3154789460, 0)])]

theorem run9_11Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 5 33 10 7 8 246271 0 9 4 512 13951 14079 [(0, 0), (1, 0), (1, 1), (2,
  1), (2, 2), (3, 2), (3, 3), (4, 3), (4, 4), (4, 5)] [(7, 1)] run9_11Hard run9_11Cuts 0 2 = true := by decide +kernel

theorem run9_11Table : hardAll true 73 0 run9_11Hard = true := by decide +kernel

theorem run9_11Codes : codes true 73 0 run9_11Cuts = true := by decide +kernel

def run9_12Hard : List Nat := []

def run9_12Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.rows .cell .cell) (.rows (.cols .cell .cell) .cell)) (.cols (.rows (.cols (.rows (.cols .cell (.rows .cell .cell))
  .cell) (.rows (.cols (.rows (.cols .cell (.rows .gone .cell)) .cell) (.rows (.cols .cell .cell) (.cols (.rows .cell .cell) (.rows .cell .cell))))
  (.cols .cell (.rows (.cols .cell (.rows .cell .cell)) .cell)))) (.cols .cell (.rows .cell .cell))) (.rows (.cols (.rows (.cols (.rows .cell (.cols
  (.rows .cell .cell) .cell)) .cell) (.cols (.rows (.cols (.rows .cell .cell) .cell) (.cols (.rows .cell .cell) (.rows .cell .cell))) (.rows .cell
  (.cols .cell .cell)))) (.rows .cell (.cols .cell .cell))) (.cols (.rows (.cols (.rows (.cols .cell .cell) .cell) (.rows (.cols (.rows .cell .cell)
  .cell) (.cols (.rows .cell .cell) (.rows .gone .cell)))) (.cols .cell (.rows .cell (.cols .cell (.rows .cell .cell))))) (.rows (.cols (.rows .cell
  (.cols .cell .cell)) .cell) (.cols (.rows (.cols (.rows .cell .cell) .cell) (.cols .cell (.rows .cell .cell))) (.rows .cell (.cols (.rows .cell
  .gone) .cell)))))))) (.cols (.cols (.rows (.cols .cell .cell) (.cols (.rows (.cols .cell .cell) (.cols .cell .cell)) .cell)) (.rows (.cols .cell
  .cell) (.cols .cell .cell))) .cell)) (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols (.rows .cell (.cols (.rows .cell (.cols .cell
  .cell)) .cell)) .cell))))], [(538260, 953820689, 0), (554645, 3129933243, 0), (620183, 957723520, 0), (636568, 3129803412, 0), (702106, 950235577,
  0), (784027, 1002740525, 0), (784029, 3099249088, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.rows (.cols .cell .cell) (.cols (.rows .cell (.cols .cell .cell)) .cell)) (.rows .cell .cell)) (.cols (.rows (.cols
  .cell (.rows .cell .cell)) .cell) (.rows (.cols (.rows (.cols .cell (.rows (.cols (.rows .cell .cell) .cell) .cell)) .cell) (.rows (.cols (.rows
  .cell .cell) (.rows (.cols (.rows .cell .cell) (.rows .cell .cell)) .cell)) (.cols .cell (.rows .cell .cell)))) (.cols (.rows .cell .cell) (.rows
  .cell .cell))))) (.cols (.cols (.rows (.cols (.rows (.cols (.rows (.cols .cell .cell) (.cols (.rows .cell .cell) .cell)) (.rows (.cols .cell .cell)
  .cell)) (.cols (.rows (.cols (.rows .cell .cell) (.rows .cell .cell)) .cell) (.rows (.cols .cell .cell) (.cols (.rows .gone .cell) .cell)))) (.rows
  (.cols .cell .cell) (.cols (.rows .cell (.cols .cell .cell)) .cell))) (.cols (.rows (.cols (.rows .cell .cell) (.rows (.cols (.rows .cell .cell)
  (.rows .cell .cell)) .cell)) .cell) (.rows (.cols (.rows (.cols .cell .cell) (.cols (.rows .cell .cell) .cell)) (.rows .cell .cell)) (.cols (.rows
  (.cols .cell (.rows .cell .cell)) (.cols (.rows .cell .cell) .cell)) (.rows (.cols (.rows .cell .cell) .cell) (.cols (.rows .cell .cell) (.rows
  .cell .cell))))))) (.rows (.cols (.rows .cell .cell) .cell) (.cols (.rows (.cols .cell .cell) (.cols (.rows .cell (.cols .cell .cell)) .cell))
  (.rows .cell .cell)))) (.cols (.rows .cell (.cols .cell .cell)) (.rows .cell (.cols .cell (.rows .cell (.cols (.rows .cell .cell) .cell)))))))
  (.cols (.cols .cell .cell) .cell))], [(833181, 1001130926, 0), (849567, 980589850, 0), (882376, 3187358233, 0), (898721, 955929607, 0), (898732,
  3171536380, 0), (931498, 3166982482, 0), (980645, 3143341291, 0), (980652, 3167468307, 0), (1013400, 1025703446, 0), (1013413, 957375305, 0),
  (1029805, 3166317195, 0)])]

theorem run9_12Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 5 33 10 7 8 246271 0 9 4 512 13951 14079 [(0, 0), (1, 0), (1, 1), (2,
  1), (2, 2), (3, 2), (3, 3), (4, 3), (4, 4), (4, 5)] [(7, 1)] run9_12Hard run9_12Cuts 2 4 = true := by decide +kernel

theorem run9_12Table : hardAll true 73 0 run9_12Hard = true := by decide +kernel

theorem run9_12Codes : codes true 73 0 run9_12Cuts = true := by decide +kernel

def run9_13Hard : List Nat := []

def run9_13Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.rows (.cols (.rows .cell (.cols (.rows (.cols .cell .cell) .cell) .cell)) .cell) .cell) .cell) (.cols .cell (.rows
  .cell .cell))) (.cols (.cols (.rows (.cols (.rows .cell .cell) (.rows (.cols .cell (.rows (.cols .cell .cell) .cell)) (.cols (.rows (.cols .cell
  .cell) .cell) .cell))) (.cols .cell .cell)) (.rows (.cols (.rows (.cols (.rows (.cols (.rows .cell .cell) .cell) (.cols (.rows .cell .cell) (.rows
  .cell .cell))) (.rows .cell (.cols .cell .cell))) (.cols (.rows (.cols (.rows .cell .cell) (.rows .cell .cell)) .cell) (.rows (.cols (.rows .gone
  .cell) .cell) (.cols .cell (.rows .cell .cell))))) (.rows (.cols .cell .cell) (.cols (.rows .cell (.cols .cell .cell)) (.rows (.cols .cell .cell)
  .cell)))) (.cols (.rows (.cols .cell (.rows .cell .cell)) (.cols (.rows .cell .cell) .cell)) (.rows (.cols (.rows (.cols (.rows .cell .cell) .cell)
  (.cols .cell (.rows .cell .cell))) (.rows (.cols (.rows .cell .cell) .cell) (.cols .cell .cell))) (.cols (.rows .cell .cell) (.rows (.cols (.rows
  .cell .cell) (.rows .cell .gone)) (.cols .cell (.rows .cell .cell)))))))) (.cols (.rows (.cols .cell .cell) (.cols (.rows (.cols .cell .cell) (.cols
  (.rows (.cols .cell .cell) (.cols (.rows .cell .cell) .cell)) .cell)) (.rows (.cols .cell .cell) (.cols .cell .cell)))) (.rows .cell (.cols .cell
  .cell))))) (.cols (.cols (.cols (.rows .cell .cell) (.rows .cell (.cols .cell .cell))) (.cols (.rows .cell (.cols (.rows (.cols .cell (.rows .cell
  .cell)) .cell) .cell)) .cell)) (.cols .cell .cell)))], [(1111717, 1009550887, 0), (1128105, 3087022135, 0), (1275566, 3097265926, 0), (1308335,
  962956613, 0)]),
  ([(1, .cols (.cols (.cols .cell .cell) (.cols (.cols (.rows (.cols (.rows (.cols .cell .cell) .cell) .cell) .cell) (.rows (.cols (.rows .cell .cell)
  (.rows (.cols .cell (.rows (.cols .cell (.rows .cell .cell)) .cell)) (.cols .cell .cell))) (.cols .cell .cell))) (.cols (.rows (.cols (.rows (.cols
  (.rows (.cols (.rows .cell .cell) (.rows .cell .cell)) .cell) (.rows (.cols .cell .cell) (.cols (.rows .cell .cell) .cell))) (.cols (.rows .cell
  .cell) (.rows (.cols .cell (.rows .cell .cell)) .cell))) (.rows (.cols (.rows .cell (.cols (.rows .cell .cell) .cell)) .cell) (.cols (.rows (.cols
  .cell .cell) (.cols (.rows .cell .cell) .cell)) (.rows .cell (.cols .cell .cell))))) (.cols (.rows (.cols .cell (.rows (.cols (.rows .cell .cell)
  .cell) .cell)) .cell) (.rows (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) (.rows (.cols .cell .cell) (.cols (.rows .gone .cell) .cell)))
  (.cols (.rows .cell .cell) (.rows (.cols .cell (.rows .cell .cell)) (.cols .cell .cell)))))) (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell)
  (.cols (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols (.rows (.cols (.rows .cell .cell) .cell) (.cols (.rows .cell .cell) .cell))
  .cell)) (.rows (.cols .cell .cell) (.cols .cell .cell))))))) (.cols (.cols (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols (.rows (.cols
  .cell .cell) .cell) .cell)) (.cols .cell (.cols .cell (.rows .cell .cell)))))], [(1357489, 3127868826, 0), (1357490, 3145949365, 0), (1373873,
  977826983, 0), (1406637, 1015476113, 0), (1488565, 941250075, 0), (1521334, 964452009, 0), (1537718, 989324147, 0)])]

theorem run9_13Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 4 33 10 7 8 246271 0 9 4 512 13951 14079 [(0, 0), (1, 0), (1, 1), (2,
  1), (2, 2), (3, 2), (3, 3), (4, 3), (4, 4)] [(7, 1)] run9_13Hard run9_13Cuts 4 6 = true := by decide +kernel

theorem run9_13Table : hardAll true 73 0 run9_13Hard = true := by decide +kernel

theorem run9_13Codes : codes true 73 0 run9_13Cuts = true := by decide +kernel

def run9_14Hard : List Nat := []

def run9_14Cuts : Marks := [([(1, .cols (.cols (.cols .cell .cell) (.cols (.cols (.rows .cell (.cols .cell (.rows .cell .cell))) (.rows .cell .cell)) (.cols (.rows (.cols (.rows
  (.cols (.rows (.cols .cell .cell) .cell) .cell) .cell) (.rows (.cols .cell (.rows .cell .cell)) .cell)) .cell) (.rows (.cols (.rows (.cols (.rows
  (.cols .cell (.rows .cell .cell)) .cell) (.rows (.cols .cell .cell) (.cols (.rows .cell .cell) (.rows .cell .cell)))) (.cols .cell (.rows (.cols
  .cell (.rows .cell .cell)) .cell))) (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols (.rows (.cols .cell .cell) (.cols (.rows .cell
  .cell) .cell)) (.rows .cell .cell)))) (.cols (.rows .cell .cell) (.rows (.cols (.rows (.cols .cell (.rows .cell .cell)) (.cols (.rows .cell .cell)
  .cell)) (.rows (.cols .cell .cell) (.cols (.rows .cell .cell) (.rows .cell .cell)))) (.cols .cell (.rows (.cols .cell (.rows .cell .cell))
  .cell)))))))) (.cols (.cols (.cols (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols (.rows (.cols (.rows .cell (.cols .cell .cell))
  .cell) (.cols (.rows (.cols (.rows .cell .cell) .cell) (.cols (.rows .cell .cell) (.rows .cell .gone))) (.rows .cell (.cols .cell .cell)))) (.rows
  .cell (.cols .cell .cell)))) (.rows (.cols .cell .cell) (.cols .cell .cell))) (.cols .cell (.rows .cell (.cols .cell .cell)))) (.cols (.cols .cell
  .cell) .cell)))], [(1619634, 1018718256, 0), (1717946, 1005798166, 0), (1734333, 3114708187, 0), (1734334, 3143737777, 0), (1750716, 999348664, 0),
  (1767102, 3110081642, 0), (1799871, 3103803428, 0), (1832640, 3090648919, 0)]),
  ([(1, .cols (.cols .cell (.cols (.cols .cell (.rows (.cols .cell (.rows (.cols .cell (.rows (.cols .cell .cell) .cell)) .cell)) .cell)) (.cols (.rows
  .cell .cell) (.rows (.cols .cell (.rows (.cols .cell .cell) .cell)) (.cols .cell (.rows .cell .cell)))))) (.cols (.cols (.cols (.rows (.cols (.rows
  (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) (.rows (.cols (.rows .cell .gone) .cell) (.cols (.rows .cell .cell) (.rows .cell .gone))))
  (.cols .cell (.rows (.cols .cell (.rows .cell .cell)) .cell))) (.rows (.cols (.rows (.cols (.rows .cell .cell) .cell) (.cols .cell .cell)) .cell)
  (.cols (.rows (.cols (.rows .cell .gone) (.rows .cell .cell)) (.cols (.rows .cell .cell) (.rows .cell .cell))) (.rows .cell (.cols .cell .cell)))))
  (.cols (.rows .cell .cell) (.rows (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) (.rows (.cols (.rows .cell .cell) .cell) (.cols (.rows
  .cell .cell) (.rows .cell .cell)))) (.cols .cell (.rows (.cols .cell (.rows .cell .cell)) (.cols .cell (.rows .cell .cell))))))) (.rows (.cols
  (.rows (.cols .cell .cell) (.cols .cell .cell)) (.rows .cell (.cols .cell .cell))) (.cols (.rows (.cols (.rows .cell (.cols .cell .cell)) (.rows
  .cell (.cols .cell .cell))) (.cols (.cols (.rows (.rows .cell .cell) (.rows .cell .cell)) (.rows .cell (.rows .cell .cell))) (.cols .cell .cell)))
  (.rows .cell (.cols .cell .cell))))) (.cols (.rows .cell (.cols (.rows .cell (.cols (.cols .cell (.rows (.rows .cell .cell) .cell)) .cell)) .cell))
  (.rows .cell .cell))) (.cols .cell .cell)))], [(1865409, 934890296, 0), (1898178, 949870742, 0), (1930947, 955450057, 0), (1947322, 1022657398, 0),
  (1996485, 958874522, 0), (1996488, 3155694435, 0), (2029254, 959091966, 0), (2078399, 1021035502, 0), (2078407, 987842775, 0), (2094792, 956983257,
  0)])]

theorem run9_14Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 5 33 10 7 8 246271 0 9 4 512 13951 14079 [(0, 0), (1, 0), (1, 1), (2,
  0), (2, 1), (2, 2), (3, 2), (3, 3), (4, 3), (4, 4), (4, 5)] [(7, 1)] run9_14Hard run9_14Cuts 6 8 = true := by decide +kernel

theorem run9_14Table : hardAll true 73 0 run9_14Hard = true := by decide +kernel

theorem run9_14Codes : codes true 73 0 run9_14Cuts = true := by decide +kernel

def run9_15Hard : List Nat := []

def run9_15Cuts : Marks := [([(1, .cols (.cols (.cols .cell (.cols .cell (.rows .cell .cell))) (.cols .cell (.cols (.rows (.cols .cell (.rows (.cols (.rows .cell .cell) .cell)
  .cell)) .cell) (.rows (.cols .cell (.rows .cell (.cols .cell .cell))) .cell)))) (.cols (.cols (.cols (.rows (.cols .cell (.cols (.rows .cell .cell)
  (.rows .cell .cell))) (.cols .cell (.cols (.rows (.cols (.rows .cell .cell) .cell) .cell) (.rows .cell .cell)))) (.cols (.rows (.cols (.rows (.cols
  (.rows .cell .cell) (.rows (.rows .cell .cell) .cell)) (.cols .cell (.rows .cell .cell))) (.rows (.cols (.rows (.rows .cell .gone) (.rows .cell
  .cell)) (.rows .cell (.rows .cell .gone))) (.cols (.rows .cell .cell) (.rows (.rows .cell .cell) .cell)))) (.cols (.rows .cell .cell) (.rows .cell
  (.cols .cell (.rows .cell (.rows .cell .cell)))))) (.rows (.cols (.rows (.cols (.rows .cell (.rows .cell .cell)) .cell) (.cols (.rows (.rows .cell
  .gone) (.rows .cell .cell)) (.rows .cell (.rows .cell .gone)))) (.rows .cell (.cols .cell .cell))) (.cols (.rows (.cols (.rows .cell .cell) (.rows
  (.rows .cell .cell) .cell)) .cell) (.rows (.cols (.rows (.rows .cell .cell) (.rows .cell .cell)) (.rows .cell (.rows .cell .cell))) (.cols (.rows
  .cell (.rows .cell .cell)) (.rows (.rows .cell .cell) .cell))))))) (.cols (.cols (.rows (.cols (.rows .cell (.cols .cell (.rows .cell .cell)))
  (.rows .cell .cell)) (.cols (.rows (.cols .cell .cell) (.cols (.rows .cell (.rows .cell .cell)) (.rows .cell (.rows .cell .cell)))) (.rows .cell
  (.cols (.rows (.rows .cell .cell) .cell) .cell)))) (.rows .cell (.cols .cell .cell))) (.cols (.rows .cell (.cols (.rows .cell (.cols (.rows .cell
  .cell) .cell)) .cell)) (.rows .cell (.cols .cell .cell))))) (.cols (.cols .cell .cell) (.cols .cell (.cols (.rows .cell .cell) .cell)))))],
  [(2127561, 953028936, 0), (2143947, 3147342172, 0), (2160330, 945523678, 0), (2193099, 3065986231, 0), (2209477, 1017609598, 0), (2209500,
  3176602101, 0), (2225868, 3097427367, 0), (2258637, 3106249943, 0), (2307752, 1039489830, 0), (2356945, 3144618780, 0)])]

theorem run9_15Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 4 33 10 7 8 246271 0 9 4 512 13951 14079 [(0, 0), (1, 0), (1, 1), (2,
  0), (2, 1), (2, 2), (3, 1), (3, 2), (3, 3), (4, 2), (4, 3), (4, 4)] [(7, 1)] run9_15Hard run9_15Cuts 8 9 = true := by decide +kernel

theorem run9_15Table : hardAll true 73 0 run9_15Hard = true := by decide +kernel

theorem run9_15Codes : codes true 73 0 run9_15Cuts = true := by decide +kernel

def run9_16Hard : List Nat := []

def run9_16Cuts : Marks := [([(1, .cols (.cols .cell (.cols (.cols (.rows .cell .cell) .cell) .cell)) (.cols (.cols (.cols (.cols (.rows .cell .cell) .cell) (.cols (.rows .cell
  (.cols (.rows .cell .cell) .cell)) (.rows (.cols (.rows .cell (.cols .cell .cell)) (.rows .cell .cell)) (.cols (.rows .cell (.cols (.rows .cell
  .cell) .cell)) .cell)))) (.cols (.cols (.rows (.cols (.rows (.cols (.rows .cell .cell) (.rows (.rows .cell .cell) (.rows .cell .cell))) .cell)
  (.rows (.cols (.rows .cell (.rows .cell .cell)) (.rows .cell .cell)) (.cols (.rows .cell .cell) (.rows (.rows .cell .cell) .cell)))) (.cols .cell
  (.rows .cell .cell))) (.rows (.cols (.rows (.cols .cell .cell) (.cols (.rows .cell (.rows .cell .cell)) .cell)) (.rows (.cols (.rows (.rows .cell
  .cell) .cell) (.rows .cell (.rows .cell .cell))) .cell)) (.cols (.rows (.cols (.rows .cell .cell) (.rows (.rows .cell .cell) .cell)) (.cols .cell
  (.rows .cell .cell))) (.rows (.cols (.rows .cell (.rows .cell .cell)) (.rows .cell (.rows .cell .cell))) (.cols (.rows .cell .cell) (.rows (.rows
  .gone .cell) .cell)))))) (.cols (.rows (.cols .cell .cell) (.cols (.rows (.cols .cell .cell) (.cols (.rows .cell (.rows .cell .cell)) (.rows .cell
  .cell))) (.rows .cell .cell))) (.rows .cell (.cols .cell .cell))))) (.cols (.cols (.cols (.rows .cell (.cols .cell (.rows .cell .cell))) .cell)
  .cell) (.cols .cell .cell))))], [(2438866, 977854974, 0), (2471651, 3176080254, 0), (2520789, 3131221974, 0), (2537173, 965187035, 0), (2569942,
  948634845, 0), (2586308, 1030725132, 0), (2602711, 3104844494, 0), (2619074, 1032504284, 0), (2619092, 1009953649, 0)]),
  ([(1, .cols (.cols (.cols .cell (.cols (.cols (.rows .cell .cell) .cell) .cell)) (.cols .cell .cell)) (.cols (.cols (.cols (.cols .cell (.rows (.cols
  (.rows (.cols .cell (.rows .cell .cell)) .cell) .cell) .cell)) (.cols .cell .cell)) (.cols (.cols (.rows .cell .cell) (.rows (.cols (.rows (.cols
  .cell (.rows .cell (.rows .cell .cell))) .cell) (.rows (.cols (.rows .cell .cell) .cell) .cell)) .cell)) (.cols (.rows (.cols (.rows (.cols (.rows
  (.rows .cell .cell) .cell) (.rows (.rows .cell .cell) .cell)) (.cols .cell (.rows .cell .cell))) (.rows (.cols (.rows .cell (.rows .cell .cell))
  .cell) (.cols (.rows (.rows .cell .cell) .cell) (.rows (.rows .cell .cell) .cell)))) (.cols (.rows .cell .cell) (.rows (.cols .cell (.rows .cell
  .cell)) .cell))) (.rows (.cols (.rows (.cols (.rows .cell .cell) .cell) (.cols (.rows .cell (.rows .cell .cell)) .cell)) .cell) (.cols (.rows (.cols
  (.rows .cell .cell) (.rows (.rows .cell .cell) (.rows .cell .cell))) (.cols .cell (.rows .cell .cell))) (.rows (.cols (.rows .cell (.rows .cell
  .cell)) .cell) (.cols (.rows (.rows .cell .cell) .cell) (.rows .cell (.rows .cell .cell))))))))) (.cols (.cols (.cols (.rows (.cols .cell (.rows
  .cell (.cols .cell .cell))) (.cols (.rows .cell (.cols .cell .cell)) .cell)) (.rows (.cols (.rows (.cols .cell .cell) .cell) .cell) (.cols .cell
  (.rows .cell (.cols .cell (.rows .cell .cell)))))) (.cols .cell .cell)) (.cols (.cols .cell (.rows .cell (.cols (.rows .cell (.cols .cell .cell))
  .cell))) .cell))))], [(2815709, 3104724279, 0), (2832092, 999577268, 0)])]

theorem run9_16Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 5 33 10 7 8 246271 0 9 4 512 13951 14079 [(0, 0), (1, 0), (2, 0), (2,
  1), (3, 1), (3, 2), (3, 3), (4, 2), (4, 3), (4, 4), (4, 5)] [(7, 1)] run9_16Hard run9_16Cuts 9 11 = true := by decide +kernel

theorem run9_16Table : hardAll true 73 0 run9_16Hard = true := by decide +kernel

theorem run9_16Codes : codes true 73 0 run9_16Cuts = true := by decide +kernel

def run9_17Hard : List Nat := []

def run9_17Cuts : Marks := [([(1, .cols (.cols (.cols (.cols .cell (.cols (.rows .cell .cell) .cell)) .cell) (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell (.cols (.cols
  .cell (.rows (.cols (.rows .cell .cell) .cell) .cell)) (.cols (.rows (.cols .cell .cell) .cell) (.rows (.cols (.rows .cell .cell) (.rows (.cols
  .cell (.rows .cell .cell)) (.cols .cell (.rows .cell .cell)))) (.cols .cell (.rows (.cols .cell (.rows (.rows .cell .cell) .cell)) .cell))))))
  (.cols (.cols (.cols (.rows (.cols (.rows (.cols (.rows (.rows .cell .cell) .cell) (.rows .cell (.rows .cell .cell))) (.cols .cell (.rows .cell
  .cell))) (.rows (.cols .cell .cell) (.cols (.rows (.rows .gone .cell) (.rows .cell .cell)) (.rows .cell (.rows .cell .cell))))) (.cols (.rows .cell
  (.cols .cell (.rows .cell .cell))) (.rows (.cols .cell (.rows .cell .cell)) .cell))) (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols
  (.rows (.cols (.rows (.rows .cell .cell) .cell) (.rows .cell (.rows .cell .cell))) (.cols (.rows (.rows .cell .cell) .cell) (.rows .cell .cell)))
  (.rows (.cols .cell .cell) (.cols (.rows (.rows .cell .gone) (.rows .cell .cell)) (.rows .cell (.rows .cell .cell))))))) (.cols (.rows .cell (.cols
  (.rows (.cols .cell .cell) (.cols .cell .cell)) .cell)) (.rows (.cols .cell (.rows .cell .cell)) (.cols (.rows .cell .cell) .cell)))) (.cols (.cols
  .cell .cell) .cell))))], [(2897631, 977250525, 0), (2930401, 3140954214, 0), (2930402, 3150245952, 0), (2963169, 952431871, 0), (3110628, 995799593,
  0), (3110629, 955191521, 0), (3143391, 1018582181, 0)]),
  ([(1, .cols (.cols (.cols .cell (.cols .cell (.cols (.rows .cell (.cols (.rows .cell .cell) .cell)) .cell))) .cell) (.cols (.cols (.cols (.cols .cell
  (.rows .cell (.cols .cell (.rows .cell (.cols .cell .cell))))) .cell) (.cols .cell (.cols (.rows .cell .cell) (.rows .cell .cell)))) (.cols (.cols
  (.cols (.rows (.cols .cell (.rows .cell (.cols .cell .cell))) .cell) (.rows (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) (.rows (.cols
  (.rows .cell .cell) (.rows (.rows .cell .cell) .cell)) .cell)) (.cols .cell .cell))) (.cols (.rows (.cols (.rows (.cols (.rows (.rows .cell .cell)
  (.rows .cell .cell)) (.rows .cell .cell)) (.cols (.rows .cell .cell) (.rows (.rows .cell .cell) .cell))) (.rows (.cols .cell (.rows .cell (.rows
  .cell .cell))) (.cols (.rows .cell (.rows .gone .cell)) (.rows .cell (.rows .cell .cell))))) (.cols (.rows .cell (.cols .cell .cell)) (.rows (.cols
  (.rows .cell .cell) (.rows (.rows .cell .cell) (.rows .cell .cell))) .cell))) (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols (.rows
  (.cols (.rows .cell (.rows .cell .cell)) (.rows .cell (.rows .cell .cell))) (.cols (.rows (.rows .cell .cell) (.rows .cell .cell)) (.rows (.rows
  .cell .gone) (.rows .cell .cell)))) (.rows (.cols .cell .cell) (.cols (.rows .cell (.rows .cell .cell)) .cell)))))) (.cols (.cols (.rows .cell
  (.cols (.rows .cell (.cols (.rows .cell .cell) .cell)) .cell)) (.rows .cell (.cols .cell .cell))) .cell))))], [(3258071, 1030519928, 0), (3258089,
  3096824058, 0), (3290865, 3166585181, 0), (3307243, 3138990484, 0), (3356362, 1037821560, 0), (3372780, 917168711, 0), (3372782, 3151265957, 0),
  (3389160, 1013647484, 0)])]

theorem run9_17Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 5 33 10 7 8 246271 0 9 4 512 13951 14079 [(0, 0), (1, 0), (2, 0), (2,
  1), (3, 1), (3, 2), (4, 2), (4, 3), (4, 4), (4, 5)] [(7, 1)] run9_17Hard run9_17Cuts 11 13 = true := by decide +kernel

theorem run9_17Table : hardAll true 73 0 run9_17Hard = true := by decide +kernel

theorem run9_17Codes : codes true 73 0 run9_17Cuts = true := by decide +kernel

def run9_18Hard : List Nat := []

def run9_18Cuts : Marks := [([(1, .cols .cell (.cols (.cols (.cols .cell (.cols .cell (.rows .cell (.cols (.rows (.cols .cell .cell) .cell) .cell)))) (.cols (.cols (.rows .cell
  (.cols .cell .cell)) .cell) (.cols .cell (.rows .cell (.cols (.rows .cell .cell) .cell))))) (.cols (.cols (.cols .cell (.rows .cell .cell)) (.cols
  (.rows (.cols .cell (.rows .cell .cell)) (.cols .cell .cell)) (.rows (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) (.rows (.cols (.rows
  (.rows .cell .cell) .cell) (.rows .cell (.rows .cell .cell))) (.cols .cell (.rows .cell .cell)))) (.cols .cell (.rows .cell .cell))))) (.cols (.cols
  (.rows (.cols (.rows (.cols (.rows .cell (.rows .cell .cell)) .cell) (.cols (.rows (.rows .gone .cell) .cell) (.rows (.rows .cell .cell) (.rows
  .cell .cell)))) (.rows .cell (.cols .cell .cell))) (.cols (.rows (.cols (.rows .cell .cell) (.rows .cell .cell)) (.cols (.rows .cell .cell) .cell))
  (.rows (.cols (.rows (.rows .cell .cell) (.rows .cell .cell)) (.rows .cell (.rows .cell .cell))) (.cols (.rows .cell .cell) (.rows (.rows .cell
  .cell) .cell))))) (.rows (.cols .cell .cell) (.cols (.rows (.cols .cell .cell) (.cols (.rows .cell (.rows .cell .cell)) .cell)) (.rows .cell (.cols
  .cell .cell))))) (.cols (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols .cell .cell)) (.rows .cell (.cols .cell .cell)))))))],
  [(3471087, 3132728655, 0), (3487471, 3088730441, 0), (3503856, 3136975054, 0), (3520240, 3121363539, 0), (3634931, 3124673796, 0), (3634932,
  3145907213, 0)]),
  ([(1, .cols .cell (.cols (.cols (.cols .cell (.cols (.rows .cell .cell) .cell)) .cell) (.cols (.cols (.cols .cell (.rows .cell (.cols (.rows (.cols
  .cell (.rows (.rows .cell .cell) .cell)) .cell) (.rows (.cols (.rows .cell .cell) .cell) .cell)))) (.cols (.rows .cell (.cols .cell .cell)) (.rows
  .cell .cell))) (.cols (.cols (.rows (.cols (.rows (.cols .cell (.rows .cell (.rows .cell .cell))) .cell) (.rows .cell .cell)) .cell) (.rows (.cols
  (.rows (.cols (.rows .cell .cell) (.rows (.rows .gone .cell) .cell)) (.cols .cell (.rows .cell .cell))) (.rows (.cols (.rows .cell (.rows .cell
  .cell)) .cell) (.cols (.rows .cell .cell) (.rows (.rows .cell .cell) .cell)))) (.cols (.rows .cell .cell) (.rows (.cols (.rows .cell .cell) (.rows
  .cell .cell)) .cell)))) (.cols (.rows (.cols (.rows .cell (.cols (.rows .cell (.rows .cell .cell)) .cell)) (.rows .cell .cell)) (.cols (.rows (.cols
  (.rows (.rows .cell .cell) .cell) (.rows (.rows .cell .cell) (.rows .cell .cell))) (.cols .cell (.rows .cell .cell))) (.rows (.cols .cell .cell)
  (.cols (.rows (.rows .gone .cell) .cell) (.rows .cell (.rows .cell .cell)))))) (.rows (.cols .cell .cell) (.cols (.rows .cell (.cols .cell .cell))
  .cell)))))))], [(3684084, 951504952, 0), (3700469, 3136215437, 0), (3733235, 1005767713, 0), (3880619, 1048419335, 0), (3880697, 3103436420, 0)])]

theorem run9_18Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 6 33 10 7 8 246271 0 9 4 512 13951 14079 [(0, 0), (1, 0), (2, 0), (2,
  1), (3, 1), (3, 2), (4, 2), (4, 3), (4, 4), (4, 6)] [(7, 1)] run9_18Hard run9_18Cuts 13 15 = true := by decide +kernel

theorem run9_18Table : hardAll true 73 0 run9_18Hard = true := by decide +kernel

theorem run9_18Codes : codes true 73 0 run9_18Cuts = true := by decide +kernel

def run9_19Hard : List Nat := []

def run9_19Cuts : Marks := [([(1, .cols .cell (.cols .cell (.cols (.cols (.cols (.rows .cell .cell) (.rows (.cols .cell .cell) .cell)) (.cols .cell (.rows .cell (.cols .cell
  (.rows .cell (.cols .cell .cell)))))) (.cols (.cols (.rows (.cols (.rows (.cols .cell .cell) .cell) .cell) .cell) (.rows .cell (.cols .cell (.rows
  .cell (.cols .cell (.rows .cell .cell)))))) (.cols (.rows (.cols (.rows .cell .cell) (.rows (.cols (.rows .cell .cell) (.rows (.rows .cell .cell)
  .cell)) (.cols .cell (.rows .cell .cell)))) (.cols .cell (.rows .cell (.cols .cell .cell)))) (.rows (.cols (.rows (.cols (.rows (.rows .cell .gone)
  (.rows .cell .cell)) (.rows .cell .cell)) (.cols (.rows .cell .cell) (.rows (.rows .cell .cell) (.rows .cell .cell)))) (.rows (.cols .cell .cell)
  (.cols (.rows .cell (.rows .gone .cell)) (.rows .cell (.rows .cell .cell))))) (.cols (.rows .cell .cell) (.rows (.cols (.rows .cell .cell) (.rows
  (.rows .cell .cell) (.rows .cell .cell))) .cell))))))))], [(3962619, 3085535131, 0), (3979003, 984218915, 0), (3995388, 3123569430, 0), (4044541,
  924586951, 0), (4060925, 984463080, 0)])]

theorem run9_19Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 6 33 10 7 8 246271 0 9 4 512 13951 14079 [(0, 0), (1, 0), (2, 0), (2,
  1), (3, 1), (3, 2), (4, 2), (4, 5), (4, 6)] [(7, 1)] run9_19Hard run9_19Cuts 15 16 = true := by decide +kernel

theorem run9_19Table : hardAll true 73 0 run9_19Hard = true := by decide +kernel

theorem run9_19Codes : codes true 73 0 run9_19Cuts = true := by decide +kernel

end AsIf.Digamma
