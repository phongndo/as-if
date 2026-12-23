import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run11. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run11_0Hard : List Nat := []

def run11_0Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(4, .cols .cell .cell)], []),
  ([], [])]

theorem run11_0Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 3 33 10 7 8 520319 0 11 7 2048 1 103 [(7, 0), (7, 1), (7, 2), (7, 3)]
  [(0, 18), (1, 10), (2, 10), (3, 3)] run11_0Hard run11_0Cuts 0 8 = true := by decide +kernel

theorem run11_0Table : hardAll true 75 0 run11_0Hard = true := by decide +kernel

theorem run11_0Codes : codes true 75 0 run11_0Cuts = true := by decide +kernel

def run11_1Hard : List Nat := []

def run11_1Cuts : Marks := [([], [(438407, 1108845010, 18)]),
  ([], []),
  ([(2, .cols .cell .cell)], []),
  ([], []),
  ([(16, .cols .cell .cell)], [(2613502, 1103006256, 10)]),
  ([(3, .cols .cell .cell)], []),
  ([], [(3600678, 1101884009, 7)]),
  ([], [(3993718, 1110083165, 21)])]

theorem run11_1Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 5 33 10 7 8 520319 0 11 7 2048 103 511 [(7, 3), (7, 4), (7, 5)] [(3,
  7), (4, 10), (5, 6)] run11_1Hard run11_1Cuts 0 8 = true := by decide +kernel

theorem run11_1Table : hardAll true 75 0 run11_1Hard = true := by decide +kernel

theorem run11_1Codes : codes true 75 0 run11_1Cuts = true := by decide +kernel

def run11_2Hard : List Nat := []

def run11_2Cuts : Marks := [([], []),
  ([], [(623415, 1094707226, 5)]),
  ([], [(1446958, 1093362085, 1)]),
  ([], []),
  ([], [(2262114, 1093208770, 0)]),
  ([], [(2630268, 1096620359, 8)]),
  ([], []),
  ([], [])]

theorem run11_2Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 6 33 10 7 8 520319 0 11 7 2048 511 1151 [(7, 5), (7, 6)] [(5, 4), (6,
  8)] run11_2Hard run11_2Cuts 0 8 = true := by decide +kernel

theorem run11_2Table : hardAll true 75 0 run11_2Hard = true := by decide +kernel

theorem run11_2Codes : codes true 75 0 run11_2Cuts = true := by decide +kernel

def run11_3Hard : List Nat := []

def run11_3Cuts : Marks := [([], []),
  ([], [(881833, 1092764892, 5)]),
  ([], []),
  ([], []),
  ([], [(2225638, 1091814496, 2), (2520347, 1092504863, 3)]),
  ([], []),
  ([], []),
  ([], [])]

theorem run11_3Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 7 33 10 7 8 520319 0 11 7 2048 1151 1791 [(7, 6), (7, 7)] [(6, 2), (7,
  4)] run11_3Hard run11_3Cuts 0 8 = true := by decide +kernel

theorem run11_3Table : hardAll true 75 0 run11_3Hard = true := by decide +kernel

theorem run11_3Codes : codes true 75 0 run11_3Cuts = true := by decide +kernel

def run11_4Hard : List Nat := [63411, 2455547]

def run11_4Cuts : Marks := [([], [(468751, 1090798629, 4)]),
  ([(4, .cols .cell (.cols .cell .cell))], []),
  ([(5, .cols .cell (.cols .cell .cell))], [(1218701, 1089301437, 1)]),
  ([], []),
  ([], []),
  ([], [(2783398, 1089489705, 1)]),
  ([], []),
  ([], [])]

theorem run11_4Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 7 33 10 7 8 520319 0 11 7 2048 1791 2431 [(7, 5), (7, 6), (7, 7)] [(7,
  5)] run11_4Hard run11_4Cuts 0 8 = true := by decide +kernel

theorem run11_4Table : hardAll true 75 0 run11_4Hard = true := by decide +kernel

theorem run11_4Codes : codes true 75 0 run11_4Cuts = true := by decide +kernel

def run11_5Hard : List Nat := [1035134]

def run11_5Cuts : Marks := [([], [(3021, 1083640950, 0)]),
  ([], []),
  ([], []),
  ([], [(1633245, 1083861470, 0), (1645383, 1085166508, 2)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run11_5Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 7 33 10 7 8 520319 0 11 7 2048 2431 3071 [(7, 6), (7, 7)] [(7, 3), (6,
  4)] run11_5Hard run11_5Cuts 0 8 = true := by decide +kernel

theorem run11_5Table : hardAll true 75 0 run11_5Hard = true := by decide +kernel

theorem run11_5Codes : codes true 75 0 run11_5Cuts = true := by decide +kernel

def run11_6Hard : List Nat := [711915, 969809, 1158289]

def run11_6Cuts : Marks := [([], [(15518, 1080510754, 5)]),
  ([(3, .cols .cell .cell), (6, .cols .cell .cell), (7, .cols .cell (.cols .cell (.cols (.rows .cell (.cols .cell (.rows .cell (.cols .cell .cell))))
  .cell)))], [(757137, 1070762125, 1)]),
  ([], []),
  ([(2, .cols (.cols (.cols .cell .cell) .cell) .cell), (3, .cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))), (6, .cols .cell (.cols .cell
  .cell))], [(1707215, 1079910212, 4), (1809733, 1075976810, 2)]),
  ([(3, .cols .cell .cell)], [(2583870, 1076552332, 3)]),
  ([], [(2661437, 1083074441, 7), (2723199, 1073906485, 1)]),
  ([], [(3173732, 1075252192, 2), (3587270, 1080888358, 4)]),
  ([], [(3968378, 1074577039, 2)])]

theorem run11_6Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 6 33 10 7 8 520319 0 11 7 2048 3071 3519 [(5, 1), (5, 2), (6, 2), (6,
  3), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6)] [(6, 6), (5, 2)] run11_6Hard run11_6Cuts 0 8 = true := by decide +kernel

theorem run11_6Table : hardAll true 75 0 run11_6Hard = true := by decide +kernel

theorem run11_6Codes : codes true 75 0 run11_6Cuts = true := by decide +kernel

def run11_7Hard : List Nat := [2854366]

def run11_7Cuts : Marks := [([(1, .cols .cell (.cols .cell (.cols (.rows (.cols .cell (.cols (.rows .cell .cell) .cell)) (.cols .cell .cell)) (.cols (.rows .cell .cell) (.rows
  (.cols .cell (.rows (.rows .cell .cell) .cell)) (.cols .cell (.rows .cell (.rows .cell (.rows (.rows .cell .cell) .cell))))))))), (2, .cols (.cols
  (.cols (.rows (.cols .cell (.rows .cell (.cols (.rows .cell (.rows .cell .cell)) .cell))) .cell) .cell) .cell) .cell)], [(77304, 1043829208, 0)]),
  ([(1, .cols .cell (.cols (.cols .cell .cell) (.cols (.cols (.rows (.cols (.rows .cell (.rows .cell .cell)) .cell) .cell) .cell) .cell))), (2, .cols
  (.cols (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) .cell) .cell) .cell)], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols (.rows .cell (.cols (.rows .cell .cell) .cell)) (.rows (.cols .cell .cell) .cell)))))], []),
  ([], [(1625584, 1056064387, 0), (1740243, 1063886400, 1), (1895917, 1057738411, 0)]),
  ([(1, .cols (.cols .cell .cell) (.cols (.cols (.cols .cell (.rows (.cols (.rows .cell .cell) .cell) .cell)) .cell) (.cols .cell (.cols .cell
  .cell)))), (2, .cols (.cols .cell .cell) .cell)], [(2108921, 1052881241, 0), (2334192, 1057661313, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols (.cols (.rows .cell (.cols .cell .cell)) .cell) .cell)))], [(2751997, 1052707802, 0), (3038683, 1064000025,
  1)]),
  ([], []),
  ([(1, .cols .cell (.cols .cell (.cols (.cols .cell (.rows (.cols .cell (.rows (.rows (.rows .cell .cell) .cell) .cell)) .cell)) .cell)))], [(3857857,
  1068269153, 1), (3923440, 1059979611, 0)])]

theorem run11_7Sweep : Plane.slim ⟨100, 374, 296, 159, 10, 12, 514, byParts⟩ 8 5 33 10 7 8 520319 0 11 7 2048 3519 3583 [(2, 0), (3, 0), (4, 0), (5,
  0), (5, 1), (6, 0), (6, 1), (6, 2), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5)] [(5, 2)] run11_7Hard run11_7Cuts 0 8 = true := by decide +kernel

theorem run11_7Table : hardAll true 75 0 run11_7Hard = true := by decide +kernel

theorem run11_7Codes : codes true 75 0 run11_7Cuts = true := by decide +kernel

end AsIf.Digamma
