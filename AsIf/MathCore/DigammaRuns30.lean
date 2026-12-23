import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run8, run9. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run8_56Hard : List Nat := [8056007]

def run8_56Cuts : Marks := [([(1, .cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols .cell (.cols (.cols (.cols (.rows (.cols .cell (.rows .cell (.cols (.rows
  (.cols .cell .cell) .cell) .cell))) .cell) .cell) (.cols .cell .cell)) (.cols (.cols (.rows (.cols (.rows (.cols .cell (.rows .cell (.cols .cell
  .cell))) .cell) (.rows (.cols (.rows .cell .cell) .cell) (.cols (.rows .cell (.cols .cell .cell)) .cell))) .cell) (.rows (.cols (.rows (.cols (.rows
  .cell .cell) (.rows .cell .cell)) (.cols .cell (.rows .cell .cell))) (.rows (.cols (.rows (.cols .cell .cell) (.cols .cell .cell)) (.rows .cell
  (.cols .cell .cell))) (.cols (.rows .cell .cell) (.rows (.cols .cell .cell) (.cols .cell .cell))))) (.cols .cell (.rows (.cols (.rows .cell .cell)
  (.rows .cell .cell)) .cell)))) (.cols (.rows (.cols (.rows (.cols .cell .cell) (.cols (.rows .cell (.cols .cell .cell)) .cell)) (.rows (.cols .cell
  (.rows (.cols .cell .cell) .cell)) (.cols .cell .cell))) (.cols (.rows (.cols (.rows (.cols .cell .cell) .cell) (.rows (.cols .cell .cell) (.cols
  .cell .cell))) (.cols (.rows .cell .cell) (.rows .cell .cell))) (.rows (.cols .cell (.rows (.cols .cell .cell) .cell)) (.cols (.rows (.cols .cell
  .cell) (.cols .cell .cell)) (.rows .cell (.cols .cell .cell)))))) (.rows (.cols .cell (.rows .cell (.cols .cell .cell))) (.cols (.rows .cell (.cols
  .cell .cell)) .cell))))))) (.cols (.cols (.cols (.cols (.cols .cell .cell) (.cols (.rows .cell .cell) .cell)) (.cols (.cols (.rows (.cols .cell
  .cell) .cell) .cell) .cell)) (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell)))], [(7957741, 964677411, 0), (7990520,
  3160825288, 0), (8023280, 3109065420, 0), (8023478, 3197901598, 0), (8088819, 3123559598, 0), (8121588, 3106451643, 0)])]

theorem run8_56Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 6 33 11 7 7 231423 0 8 3 256 27647 28159 [(0, 0), (0, 1), (1, 1), (1,
  2), (2, 2), (2, 3), (3, 3), (3, 4), (3, 5), (3, 6)] [(9, 1)] run8_56Hard run8_56Cuts 30 31 = true := by decide +kernel

theorem run8_56Table : hardAll true 72 0 run8_56Hard = true := by decide +kernel

theorem run8_56Codes : codes true 72 0 run8_56Cuts = true := by decide +kernel

def run8_57Hard : List Nat := []

def run8_57Cuts : Marks := [([(1, .cols (.cols (.cols .cell (.cols (.cols (.cols .cell (.rows (.cols .cell (.rows (.cols .cell .cell) .cell)) .cell)) .cell) .cell)) (.cols .cell
  (.cols (.cols .cell (.cols .cell (.rows (.cols .cell (.rows .cell .cell)) .cell))) (.cols (.cols (.rows .cell .cell) (.rows .cell (.cols (.rows
  .cell (.cols .cell (.rows .cell (.cols .cell .cell)))) .cell))) (.cols (.rows (.cols (.rows .cell (.cols (.rows .cell (.cols .cell .cell)) .cell))
  (.rows (.cols (.rows .cell .cell) (.rows (.cols .cell .cell) (.cols .cell .cell))) (.cols .cell .cell))) (.cols (.rows .cell (.cols .cell .cell))
  (.rows .cell .cell))) (.rows (.cols (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols (.rows (.cols .cell .cell) .cell) (.rows (.cols
  .cell .cell) (.cols .cell .cell)))) (.rows .cell (.cols .cell .cell))) (.cols (.rows (.cols .cell (.rows (.cols .cell .cell) .cell)) .cell) (.rows
  (.cols (.rows (.cols .cell .cell) (.cols .cell .cell)) (.rows .cell .cell)) (.cols (.rows .cell .cell) (.rows (.cols .cell .cell) .cell))))))))))
  (.cols (.cols (.cols (.cols (.cols (.rows (.cols .cell (.rows (.cols .cell .cell) .cell)) (.cols (.rows (.cols .cell .cell) (.cols (.rows (.cols
  .cell .cell) (.cols .cell .cell)) .cell)) (.rows .cell (.cols .cell .cell)))) (.rows .cell .cell)) (.cols (.rows .cell (.cols (.rows .cell (.cols
  .cell (.rows .cell .cell))) .cell)) .cell)) (.cols .cell (.cols (.rows .cell .cell) .cell))) (.cols .cell .cell)) (.cols (.cols .cell .cell)
  .cell)))], [(8154340, 1020311299, 0), (8219695, 1049832214, 0), (8219885, 1015296860, 0), (8219896, 3106888950, 0), (8219910, 3165400543, 0),
  (8252665, 967165363, 0), (8285435, 3124055351, 0), (8285453, 3168907863, 0), (8318201, 998966984, 0), (8318204, 3110350201, 0), (8350973, 964959648,
  0), (8383739, 1000981757, 0), (8383918, 3196744725, 0)])]

theorem run8_57Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 6 33 11 7 7 231423 0 8 3 256 27647 28159 [(0, 0), (0, 1), (1, 1), (1,
  2), (2, 2), (2, 3), (3, 3), (3, 4), (3, 5), (3, 6)] [(9, 1)] run8_57Hard run8_57Cuts 31 32 = true := by decide +kernel

theorem run8_57Table : hardAll true 72 0 run8_57Hard = true := by decide +kernel

theorem run8_57Codes : codes true 72 0 run8_57Cuts = true := by decide +kernel

def run8_58Hard : List Nat := [4255283, 6680300]

def run8_58Cuts : Marks := [([(1, .cols (.cols .cell (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell))) .cell)], [(4255296, 3209353971, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))) .cell)], []),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell))], []),
  ([(1, .cols (.cols (.cols .cell .cell) .cell) .cell)], []),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols (.cols .cell .cell) .cell)], [(5795611, 3213386684, 0)]),
  ([(1, .cols (.cols .cell .cell) .cell)], [(6057815, 3214179600, 0)]),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols (.cols .cell .cell) (.cols .cell .cell))], []),
  ([(1, .cols (.cols .cell .cell) (.cols .cell .cell))], []),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([(1, .cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell (.cols .cell .cell)) .cell))], []),
  ([(1, .cols (.cols (.cols .cell .cell) .cell) .cell)], []),
  ([(1, .cols (.cols .cell .cell) (.cols .cell (.cols (.cols .cell .cell) .cell)))], []),
  ([(1, .cols (.cols (.cols (.cols .cell (.cols .cell (.cols .cell (.rows .cell (.cols (.rows (.cols .cell .cell) .cell) .cell))))) .cell) (.cols .cell
  .cell)) .cell)], [])]

theorem run8_58Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 8 33 11 7 7 231423 0 8 3 256 28159 28671 [(1, 1), (1, 2), (2, 2), (2,
  3), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)] [(9, 1)] run8_58Hard run8_58Cuts 16 32 = true := by decide +kernel

theorem run8_58Table : hardAll true 72 0 run8_58Hard = true := by decide +kernel

theorem run8_58Codes : codes true 72 0 run8_58Cuts = true := by decide +kernel

def run8_59Hard : List Nat := []

def run8_59Cuts : Marks := [([(5, .cols .cell (.cols .cell .cell))], []),
  ([(5, .cols .cell (.cols (.cols .cell .cell) .cell))], []),
  ([(5, .cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell))], []),
  ([(5, .cols .cell .cell)], []),
  ([(5, .cols .cell .cell)], [(5435887, 3224116702, 4)]),
  ([(5, .cols .cell .cell)], []),
  ([(5, .cols (.cols .cell (.cols .cell (.cols .cell (.cols (.cols (.rows (.cols .cell (.rows .cell (.cols (.rows .cell (.cols .cell .cell)) .cell)))
  .cell) .cell) .cell)))) (.cols .cell .cell))], []),
  ([(5, .cols (.cols .cell .cell) .cell)], [(6123583, 3218050771, 4)]),
  ([(4, .cols .cell .cell), (5, .cols .cell .cell)], []),
  ([(5, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell)], []),
  ([(2, .cols (.cols (.cols .cell .cell) .cell) .cell), (4, .cols .cell .cell), (5, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell)], []),
  ([(3, .cols .cell .cell), (4, .cols .cell .cell), (5, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols .cell .cell), (5, .cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols .cell .cell)))], []),
  ([(5, .cols (.cols .cell .cell) (.cols (.cols (.cols (.cols .cell (.cols .cell (.cols (.rows (.cols .cell .cell) .cell) .cell))) .cell) .cell)
  .cell))], []),
  ([(1, .cols .cell .cell), (2, .cols (.cols .cell .cell) .cell), (5, .cols (.cols .cell .cell) .cell)], [(8089852, 3220500944, 4)]),
  ([(5, .cols .cell .cell)], [])]

theorem run8_59Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 8 33 11 7 7 231423 0 8 3 256 28671 30207 [(0, 0), (0, 1), (1, 1), (1,
  2), (2, 1), (2, 2), (2, 3), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)] [(9, 1), (8, 4)] run8_59Hard run8_59Cuts 16 32 = true :=
  by decide +kernel

theorem run8_59Table : hardAll true 72 0 run8_59Hard = true := by decide +kernel

theorem run8_59Codes : codes true 72 0 run8_59Cuts = true := by decide +kernel

def run8_60Hard : List Nat := []

def run8_60Cuts : Marks := [([(15, .cols .cell (.cols .cell .cell))], [(4422022, 3243902996, 10)]),
  ([], []),
  ([], []),
  ([(5, .cols .cell (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell) .cell)), (14, .cols .cell (.cols .cell .cell))], []),
  ([(14, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([(13, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([(14, .cols .cell (.cols .cell .cell))], []),
  ([], [(6847232, 3248136301, 7)]),
  ([], [(7173681, 3235134820, 14)]),
  ([], []),
  ([(11, .cols (.cols .cell .cell) .cell), (13, .cols .cell .cell)], [(7699778, 3256984573, 1)]),
  ([(13, .cols .cell .cell)], []),
  ([], [])]

theorem run8_60Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 8 33 11 7 7 231423 0 8 3 256 30207 32191 [(3, 0), (3, 1), (3, 2), (3,
  3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)] [(8, 3), (7, 7), (6, 5)] run8_60Hard run8_60Cuts 16 32 = true := by decide +kernel

theorem run8_60Table : hardAll true 72 0 run8_60Hard = true := by decide +kernel

theorem run8_60Codes : codes true 72 0 run8_60Cuts = true := by decide +kernel

def run8_61Hard : List Nat := []

def run8_61Cuts : Marks := [([], []),
  ([], []),
  ([], [(4882165, 3270075309, 15)]),
  ([], [(5176997, 3266362788, 17)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([], [(6782465, 3261578650, 21)]),
  ([], []),
  ([(15, .cols .cell (.cols (.cols .cell .cell) .cell))], []),
  ([(8, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run8_61Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 6 33 11 7 7 231423 0 8 3 256 32191 32711 [(3, 1), (3, 2), (3, 3), (3,
  4), (3, 5), (3, 6)] [(6, 2), (5, 7), (4, 7), (3, 7)] run8_61Hard run8_61Cuts 16 32 = true := by decide +kernel

theorem run8_61Table : hardAll true 72 0 run8_61Hard = true := by decide +kernel

theorem run8_61Codes : codes true 72 0 run8_61Cuts = true := by decide +kernel

def run8_62Hard : List Nat := []

def run8_62Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(6946795, 3301066582, 14)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run8_62Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 2 33 11 7 7 231423 0 8 3 256 32711 32766 [(3, 0), (3, 1), (3, 2)] [(2,
  7), (1, 8), (0, 11)] run8_62Hard run8_62Cuts 16 32 = true := by decide +kernel

theorem run8_62Table : hardAll true 72 0 run8_62Hard = true := by decide +kernel

theorem run8_62Codes : codes true 72 0 run8_62Cuts = true := by decide +kernel

def run8_63Hard : List Nat := []

def run8_63Cuts : Marks := [([], []),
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

theorem run8_63Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 0 33 11 7 7 231423 0 8 3 256 32766 32768 [(3, 0)] [(0, 2)] run8_63Hard
  run8_63Cuts 16 32 = true := by decide +kernel

theorem run8_63Table : hardAll true 72 0 run8_63Hard = true := by decide +kernel

theorem run8_63Codes : codes true 72 0 run8_63Cuts = true := by decide +kernel

def run9_0Hard : List Nat := []

def run9_0Cuts : Marks := [([], []),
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

theorem run9_0Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 1 33 10 7 8 246271 0 9 4 512 1 35 [(4, 0), (4, 1)] [(0, 18), (1, 8)]
  run9_0Hard run9_0Cuts 0 16 = true := by decide +kernel

theorem run9_0Table : hardAll true 73 0 run9_0Hard = true := by decide +kernel

theorem run9_0Codes : codes true 73 0 run9_0Cuts = true := by decide +kernel

def run9_1Hard : List Nat := []

def run9_1Cuts : Marks := [([], []),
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

theorem run9_1Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 4 33 10 7 8 246271 0 9 4 512 35 207 [(4, 1), (4, 2), (4, 3), (4, 4)]
  [(1, 2), (2, 10), (3, 10), (4, 3)] run9_1Hard run9_1Cuts 0 16 = true := by decide +kernel

theorem run9_1Table : hardAll true 73 0 run9_1Hard = true := by decide +kernel

theorem run9_1Codes : codes true 73 0 run9_1Cuts = true := by decide +kernel

def run9_2Hard : List Nat := [1049257]

def run9_2Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1130747, 1116679718, 17)]),
  ([], []),
  ([], []),
  ([], [(1835358, 1112847972, 12)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run9_2Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 6 33 10 7 8 246271 0 9 4 512 207 831 [(4, 4), (4, 5), (4, 6)] [(4, 7),
  (5, 10), (6, 3)] run9_2Hard run9_2Cuts 0 16 = true := by decide +kernel

theorem run9_2Table : hardAll true 73 0 run9_2Hard = true := by decide +kernel

theorem run9_2Codes : codes true 73 0 run9_2Cuts = true := by decide +kernel

def run9_3Hard : List Nat := []

def run9_3Cuts : Marks := [([], []),
  ([(4, .cols .cell .cell)], []),
  ([], []),
  ([], [(919429, 1097297333, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(2343871, 1102775294, 11)]),
  ([], []),
  ([], []),
  ([(14, .cols (.cols .cell .cell) .cell)], []),
  ([(4, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run9_3Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 7 33 10 7 8 246271 0 9 4 512 831 2175 [(4, 4), (4, 5), (4, 6), (4, 7)]
  [(6, 7), (7, 7)] run9_3Hard run9_3Cuts 0 16 = true := by decide +kernel

theorem run9_3Table : hardAll true 73 0 run9_3Hard = true := by decide +kernel

theorem run9_3Codes : codes true 73 0 run9_3Cuts = true := by decide +kernel

def run9_4Hard : List Nat := []

def run9_4Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(2837261, 1094443151, 4)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3918530, 1094721629, 5)]),
  ([], [])]

theorem run9_4Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 8 33 10 7 8 246271 0 9 4 512 2175 4095 [(4, 7), (4, 8)] [(7, 3), (8, 6)]
  run9_4Hard run9_4Cuts 0 16 = true := by decide +kernel

theorem run9_4Table : hardAll true 73 0 run9_4Hard = true := by decide +kernel

theorem run9_4Codes : codes true 73 0 run9_4Cuts = true := by decide +kernel

def run9_5Hard : List Nat := []

def run9_5Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [(988388, 1090788086, 1)]),
  ([(2, .cols .cell (.cols .cell .cell))], []),
  ([], [(1529486, 1090471697, 0)]),
  ([], [(1675990, 1091348154, 3)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run9_5Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 9 33 10 7 8 246271 0 9 4 512 4095 6143 [(4, 7), (4, 8), (4, 9)] [(8, 4),
  (9, 2)] run9_5Hard run9_5Cuts 0 16 = true := by decide +kernel

theorem run9_5Table : hardAll true 73 0 run9_5Hard = true := by decide +kernel

theorem run9_5Codes : codes true 73 0 run9_5Cuts = true := by decide +kernel

def run9_6Hard : List Nat := []

def run9_6Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1153467, 1089190676, 3)]),
  ([], []),
  ([], []),
  ([], []),
  ([(2, .cols .cell .cell)], []),
  ([], []),
  ([(4, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run9_6Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 9 33 10 7 8 246271 0 9 4 512 6143 8191 [(4, 8), (4, 9)] [(9, 4)]
  run9_6Hard run9_6Cuts 0 16 = true := by decide +kernel

theorem run9_6Table : hardAll true 73 0 run9_6Hard = true := by decide +kernel

theorem run9_6Codes : codes true 73 0 run9_6Cuts = true := by decide +kernel

end AsIf.Digamma
