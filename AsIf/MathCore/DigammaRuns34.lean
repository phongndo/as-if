import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run9, run10. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run9_47Hard : List Nat := []

def run9_47Cuts : Marks := [([], [(4210452, 3262835750, 2)]),
  ([], []),
  ([], [(4832642, 3247889774, 17), (4914456, 3245522917, 19)]),
  ([(19, .cols .cell .cell)], []),
  ([], [(5438732, 3245113346, 19)]),
  ([], []),
  ([], []),
  ([], []),
  ([(20, .cols .cell .cell)], [(6356448, 3250169011, 14)]),
  ([], []),
  ([], [(6995211, 3244971327, 19)]),
  ([(20, .cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))))], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run9_47Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 6 33 10 7 8 246271 0 9 4 512 15615 16191 [(4, 1), (4, 2), (4, 3), (4,
  4), (4, 5), (4, 6)] [(6, 2), (5, 10), (4, 8)] run9_47Hard run9_47Cuts 16 32 = true := by decide +kernel

theorem run9_47Table : hardAll true 73 0 run9_47Hard = true := by decide +kernel

theorem run9_47Codes : codes true 73 0 run9_47Cuts = true := by decide +kernel

def run9_48Hard : List Nat := []

def run9_48Cuts : Marks := [([], []),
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

theorem run9_48Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 4 33 10 7 8 246271 0 9 4 512 16191 16349 [(4, 1), (4, 2), (4, 3), (4,
  4)] [(4, 2), (3, 10), (2, 10), (1, 3)] run9_48Hard run9_48Cuts 16 32 = true := by decide +kernel

theorem run9_48Table : hardAll true 73 0 run9_48Hard = true := by decide +kernel

theorem run9_48Codes : codes true 73 0 run9_48Cuts = true := by decide +kernel

def run9_49Hard : List Nat := []

def run9_49Cuts : Marks := [([], []),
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

theorem run9_49Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 1 33 10 7 8 246271 0 9 4 512 16349 16383 [(4, 0), (4, 1)] [(1, 8), (0,
  18)] run9_49Hard run9_49Cuts 16 32 = true := by decide +kernel

theorem run9_49Table : hardAll true 73 0 run9_49Hard = true := by decide +kernel

theorem run9_49Codes : codes true 73 0 run9_49Cuts = true := by decide +kernel

def run9_50Hard : List Nat := []

def run9_50Cuts : Marks := [([], []),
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

theorem run9_50Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 0 33 10 7 8 246271 0 9 4 512 16383 16384 [(4, 0)] [(0, 1)] run9_50Hard
  run9_50Cuts 16 32 = true := by decide +kernel

theorem run9_50Table : hardAll true 73 0 run9_50Hard = true := by decide +kernel

theorem run9_50Codes : codes true 73 0 run9_50Cuts = true := by decide +kernel

def run10_0Hard : List Nat := []

def run10_0Cuts : Marks := [([], []),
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

theorem run10_0Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 1 33 10 6 7 254207 0 10 5 1024 1 39 [(5, 0), (5, 1)] [(0, 18), (1, 10)]
  run10_0Hard run10_0Cuts 0 16 = true := by decide +kernel

theorem run10_0Table : hardAll true 74 0 run10_0Hard = true := by decide +kernel

theorem run10_0Codes : codes true 74 0 run10_0Cuts = true := by decide +kernel

def run10_1Hard : List Nat := []

def run10_1Cuts : Marks := [([], []),
  ([(7, .cols .cell .cell)], []),
  ([], [(540763, 1120007597, 13)]),
  ([], [(786561, 1116533372, 8)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(2957528, 1110723259, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run10_1Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 4 33 10 6 7 254207 0 10 5 1024 39 239 [(5, 2), (5, 3), (5, 4)] [(2,
  10), (3, 10), (4, 5)] run10_1Hard run10_1Cuts 0 16 = true := by decide +kernel

theorem run10_1Table : hardAll true 74 0 run10_1Hard = true := by decide +kernel

theorem run10_1Codes : codes true 74 0 run10_1Cuts = true := by decide +kernel

def run10_2Hard : List Nat := []

def run10_2Cuts : Marks := [([], []),
  ([(10, .cols (.cols .cell .cell) .cell)], []),
  ([], [(655687, 1107258356, 12)]),
  ([], [(868831, 1103070477, 7)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1835370, 1106045306, 11)]),
  ([(12, .cols .cell .cell)], []),
  ([(10, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3523247, 1100443604, 2), (3621242, 1105624096, 11)]),
  ([], []),
  ([], [])]

theorem run10_2Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 6 33 10 6 7 254207 0 10 5 1024 239 831 [(5, 3), (5, 4), (5, 5), (5, 6)]
  [(4, 5), (5, 10), (6, 3)] run10_2Hard run10_2Cuts 0 16 = true := by decide +kernel

theorem run10_2Table : hardAll true 74 0 run10_2Hard = true := by decide +kernel

theorem run10_2Codes : codes true 74 0 run10_2Cuts = true := by decide +kernel

def run10_3Hard : List Nat := [574852]

def run10_3Cuts : Marks := [([], []),
  ([], []),
  ([], [(615297, 1098668856, 10)]),
  ([], [(861408, 1095850790, 5)]),
  ([], [(1221642, 1097409039, 8)]),
  ([], []),
  ([], [(1655616, 1099233619, 11)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run10_3Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 7 33 10 6 7 254207 0 10 5 1024 831 1919 [(5, 6), (5, 7)] [(6, 7), (7,
  5)] run10_3Hard run10_3Cuts 0 16 = true := by decide +kernel

theorem run10_3Table : hardAll true 74 0 run10_3Hard = true := by decide +kernel

theorem run10_3Codes : codes true 74 0 run10_3Cuts = true := by decide +kernel

def run10_4Hard : List Nat := []

def run10_4Cuts : Marks := [([], []),
  ([], []),
  ([], [(583828, 1092409620, 4)]),
  ([], [(862985, 1091247944, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(2935525, 1091518510, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run10_4Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 8 33 10 6 7 254207 0 10 5 1024 1919 3071 [(5, 7), (5, 8)] [(7, 5), (8,
  2)] run10_4Hard run10_4Cuts 0 16 = true := by decide +kernel

theorem run10_4Table : hardAll true 74 0 run10_4Hard = true := by decide +kernel

theorem run10_4Codes : codes true 74 0 run10_4Cuts = true := by decide +kernel

def run10_5Hard : List Nat := [200177]

def run10_5Cuts : Marks := [([], []),
  ([], [(429377, 1090204371, 3)]),
  ([(5, .cols .cell (.cols .cell (.cols .cell (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) .cell))))], []),
  ([], []),
  ([], []),
  ([(5, .cols .cell .cell)], [(1363451, 1089918546, 3)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3091773, 1090643697, 3)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run10_5Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 8 33 10 6 7 254207 0 10 5 1024 3071 4351 [(3, 3), (4, 3), (4, 4), (5,
  4), (5, 5), (5, 6), (5, 7), (5, 8)] [(8, 5)] run10_5Hard run10_5Cuts 0 16 = true := by decide +kernel

theorem run10_5Table : hardAll true 74 0 run10_5Hard = true := by decide +kernel

theorem run10_5Codes : codes true 74 0 run10_5Cuts = true := by decide +kernel

def run10_6Hard : List Nat := [119648, 2020130]

def run10_6Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [(1004997, 1084326614, 1), (1005126, 1083853631, 0)]),
  ([], []),
  ([], []),
  ([], [(1586358, 1085357557, 2), (1782327, 1087227449, 4)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run10_6Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 8 33 10 6 7 254207 0 10 5 1024 4351 5759 [(5, 7), (5, 8)] [(8, 5), (7,
  1)] run10_6Hard run10_6Cuts 0 16 = true := by decide +kernel

theorem run10_6Table : hardAll true 74 0 run10_6Hard = true := by decide +kernel

theorem run10_6Codes : codes true 74 0 run10_6Cuts = true := by decide +kernel

def run10_7Hard : List Nat := []

def run10_7Cuts : Marks := [([], []),
  ([], [(284880, 1079101534, 3), (326198, 1073954950, 0), (424437, 1075093382, 1), (431877, 1082956297, 6), (506223, 1077146742, 2)]),
  ([], []),
  ([], []),
  ([(6, .cols .cell .cell)], [(1267670, 1082194695, 5)]),
  ([(1, .cols .cell .cell)], [(1555027, 1073993132, 0)]),
  ([], []),
  ([(4, .cols .cell .cell)], [(1857930, 1077356733, 1), (2046487, 1075241118, 0)]),
  ([], [(2300100, 1080120829, 3)]),
  ([(1, .cols .cell .cell)], [(2545622, 1082455247, 5), (2595137, 1078660162, 2)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], [(2767195, 1078373369, 2)]),
  ([], [(3028951, 1082541027, 5)]),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([], []),
  ([], [(4085573, 1083405724, 6), (4126543, 1083368238, 6)])]

theorem run10_7Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 7 33 10 6 7 254207 0 10 5 1024 5759 6783 [(5, 4), (5, 5), (5, 6), (5,
  7)] [(7, 8)] run10_7Hard run10_7Cuts 0 16 = true := by decide +kernel

theorem run10_7Table : hardAll true 74 0 run10_7Hard = true := by decide +kernel

theorem run10_7Codes : codes true 74 0 run10_7Cuts = true := by decide +kernel

def run10_8Hard : List Nat := []

def run10_8Cuts : Marks := [([(3, .cols .cell .cell)], [(146159, 1066718701, 2)]),
  ([(1, .cols .cell (.cols (.cols (.cols (.rows .cell .cell) .cell) .cell) .cell))], []),
  ([], [(596796, 1061715057, 1), (621428, 1054930437, 0), (711456, 1064652623, 1)]),
  ([], []),
  ([(1, .cols .cell (.cols (.cols .cell .cell) .cell))], [(1268606, 1055070352, 0)]),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([(3, .cols .cell .cell)], []),
  ([(1, .cols .cell .cell)], []),
  ([], [(2202419, 1065356884, 1), (2218818, 1063899086, 0)]),
  ([], []),
  ([(3, .cols (.cols (.cols .cell .cell) .cell) .cell)], []),
  ([(3, .cols .cell (.cols .cell .cell))], []),
  ([(3, .cols .cell (.cols .cell .cell))], []),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([(3, .cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell)], []),
  ([(3, .cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell) .cell)], [])]

theorem run10_8Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 7 33 10 6 7 254207 0 10 5 1024 6783 7039 [(4, 2), (5, 2), (5, 3), (5,
  4), (5, 5), (5, 6), (5, 7)] [(7, 1), (6, 2)] run10_8Hard run10_8Cuts 0 16 = true := by decide +kernel

theorem run10_8Table : hardAll true 74 0 run10_8Hard = true := by decide +kernel

theorem run10_8Codes : codes true 74 0 run10_8Cuts = true := by decide +kernel

def run10_9Hard : List Nat := []

def run10_9Cuts : Marks := [([(1, .cols (.cols .cell (.cols .cell (.cols (.rows (.cols .cell (.rows .cell (.cols (.rows .cell .cell) .cell))) .cell) (.rows .cell .cell))))
  (.cols (.cols (.cols (.rows .cell .cell) (.rows .cell .cell)) (.cols (.rows (.cols (.rows .cell .cell) (.rows (.cols .cell (.rows .cell .cell))
  (.cols .cell (.rows .cell .cell)))) .cell) (.rows (.cols (.rows (.cols (.rows .cell (.rows (.rows .cell .cell) .cell)) .cell) (.cols (.rows .cell
  (.rows .cell .cell)) (.rows (.rows .cell (.rows .cell .cell)) (.rows (.rows .cell .cell) .cell)))) (.rows (.cols .cell .cell) (.cols .cell .cell)))
  (.cols (.rows (.cols (.rows .cell (.rows (.rows .cell .cell) .cell)) (.rows .cell .cell)) .cell) (.rows (.cols (.rows (.rows .cell (.rows .gone
  .cell)) (.rows .cell .cell)) (.rows (.rows .cell (.rows .cell .cell)) .cell)) (.cols (.rows .cell .cell) (.rows (.rows .cell (.rows .cell .cell))
  (.rows .cell (.rows .cell .cell))))))))) (.cols (.cols (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols (.rows (.cols .cell .cell)
  (.cols (.rows (.rows .cell .cell) (.rows (.rows .cell .cell) .cell)) .cell)) (.rows (.cols .cell (.rows .cell .cell)) .cell))) (.rows (.cols .cell
  (.rows (.cols .cell .cell) .cell)) (.cols .cell .cell))) (.cols (.rows (.cols .cell .cell) (.cols .cell .cell)) .cell))))], [(39851, 976644823, 0),
  (97196, 969698934, 0), (129965, 3141204833, 0), (138157, 3136817583, 0), (154541, 937225186, 0), (179128, 3181088045, 0), (187310, 3142928972, 0),
  (220078, 974263966, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell (.cols .cell (.rows (.cols .cell (.rows .cell (.cols .cell (.rows (.rows .cell .cell) .cell)))) .cell)))) (.cols
  (.cols (.cols (.rows .cell .cell) (.rows .cell .cell)) (.cols (.rows .cell .cell) (.rows (.cols .cell (.rows (.cols (.rows .cell .cell) (.rows
  (.rows .cell .cell) .cell)) (.cols (.rows .cell .cell) .cell))) .cell))) (.cols (.cols (.rows (.cols (.rows (.cols (.rows (.rows (.rows .cell .gone)
  (.rows .cell .cell)) (.rows .cell .cell)) (.rows .cell .cell)) (.cols (.rows .cell .cell) (.rows (.rows (.rows .cell .cell) (.rows .cell .cell))
  (.rows .cell .cell)))) (.rows (.cols .cell .cell) (.cols .cell .cell))) (.cols (.rows (.cols .cell (.rows .cell .cell)) (.cols (.rows .cell .cell)
  .cell)) (.rows (.cols (.rows (.rows (.rows .gone .cell) .cell) (.rows .cell .cell)) (.rows .cell (.rows .cell (.rows .cell .cell)))) (.cols (.rows
  .cell .cell) (.rows (.rows (.rows .gone .cell) .cell) (.rows (.rows .cell .cell) .cell)))))) (.rows (.cols .cell .cell) (.cols (.rows (.cols .cell
  .cell) (.cols (.rows .cell (.rows .cell (.rows .cell .cell))) .cell)) (.rows .cell .cell)))) (.cols (.rows .cell (.cols .cell .cell)) .cell))))],
  [(269230, 1003273065, 0), (277423, 949672183, 0), (400305, 3104193760, 0), (441266, 3140274154, 0), (465842, 957650116, 0)])]

theorem run10_9Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 4 33 10 6 7 254207 0 10 5 1024 7039 7103 [(0, 0), (1, 0), (2, 0), (3,
  0), (3, 1), (4, 1), (4, 2), (5, 2), (5, 3), (5, 4)] [(6, 1)] run10_9Hard run10_9Cuts 0 2 = true := by decide +kernel

theorem run10_9Table : hardAll true 74 0 run10_9Hard = true := by decide +kernel

theorem run10_9Codes : codes true 74 0 run10_9Cuts = true := by decide +kernel

end AsIf.Digamma
