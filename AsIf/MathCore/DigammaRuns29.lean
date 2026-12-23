import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run8. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run8_39Hard : List Nat := [5004319, 7103150, 8347657]

def run8_39Cuts : Marks := [([], []),
  ([(4, .cols .cell (.cols (.cols .cell (.cols (.cols .cell (.rows .cell .cell)) .cell)) .cell))], [(4710913, 1075944871, 0)]),
  ([], []),
  ([], [(5202566, 1075721246, 0)]),
  ([(4, .cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell)))], []),
  ([(2, .cols .cell .cell)], [(5659960, 1079288698, 1)]),
  ([], [(5823777, 1079388321, 1), (5956224, 1075964629, 0)]),
  ([(2, .cols .cell .cell), (3, .cols (.cols (.cols (.cols (.cols .cell (.rows .cell (.cols .cell .cell))) .cell) .cell) .cell) .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7626104, 1079694399, 1)]),
  ([], []),
  ([], [])]

theorem run8_39Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 10 33 11 7 7 231423 0 8 3 256 21503 25599 [(2, 4), (2, 5), (3, 5), (3,
  6), (3, 7), (3, 8), (3, 9), (3, 10)] [(10, 4)] run8_39Hard run8_39Cuts 16 32 = true := by decide +kernel

theorem run8_39Table : hardAll true 72 0 run8_39Hard = true := by decide +kernel

theorem run8_39Codes : codes true 72 0 run8_39Cuts = true := by decide +kernel

def run8_40Hard : List Nat := []

def run8_40Cuts : Marks := [([], []),
  ([(3, .cols (.cols .cell (.cols .cell (.cols (.cols .cell (.rows (.cols (.rows .cell .cell) .cell) .cell)) .cell))) .cell)], []),
  ([], []),
  ([(1, .cols .cell (.cols (.cols .cell (.cols (.cols .cell (.rows .cell .cell)) .cell)) .cell))], []),
  ([(1, .cols .cell (.cols (.cols .cell (.cols .cell (.cols (.rows .cell .cell) .cell))) .cell)), (3, .cols (.cols .cell (.cols .cell (.cols .cell
  .cell))) .cell)], [(5367652, 1069448269, 1), (5433177, 1069574116, 1)]),
  ([], [(5531070, 1072671287, 2)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], []),
  ([(2, .cols .cell .cell)], [(6285205, 1069602850, 1)]),
  ([(1, .cols .cell (.cols (.cols .cell (.cols .cell (.cols .cell (.rows .cell .cell)))) .cell)), (3, .cols .cell (.cols .cell (.cols .cell .cell)))],
  [(6481907, 1068957977, 1)]),
  ([(1, .cols .cell .cell)], [(6580047, 1070320014, 1)]),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([(1, .cols .cell .cell), (3, .cols .cell .cell)], []),
  ([(3, .cols .cell (.cols .cell .cell))], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], []),
  ([], [(8382083, 1072817846, 1)])]

theorem run8_40Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 9 33 11 7 7 231423 0 8 3 256 25599 27135 [(1, 3), (2, 3), (2, 4), (3,
  4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9)] [(9, 3)] run8_40Hard run8_40Cuts 16 32 = true := by decide +kernel

theorem run8_40Table : hardAll true 72 0 run8_40Hard = true := by decide +kernel

theorem run8_40Codes : codes true 72 0 run8_40Cuts = true := by decide +kernel

def run8_41Hard : List Nat := []

def run8_41Cuts : Marks := [([(1, .cols .cell (.cols .cell (.cols (.cols (.cols .cell (.rows .cell (.cols (.cols .cell .cell) .cell))) .cell) (.cols (.cols .cell (.cols (.rows
  .cell .cell) .cell)) (.cols (.cols .cell (.rows .cell (.cols (.rows (.cols .cell .cell) .cell) .cell))) (.cols .cell .cell))))))], [(4287444,
  1041259464, 0), (4385738, 1042671025, 0)]),
  ([(1, .cols .cell (.cols (.cols .cell .cell) .cell))], [(4484075, 1040223182, 0), (4549125, 1060866713, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols (.cols .cell (.rows .cell .cell)) .cell)))))], [(4746079, 1051240732, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], []),
  ([(1, .cols .cell .cell)], []),
  ([(1, .cols .cell .cell)], []),
  ([(1, .cols (.cols .cell .cell) (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell) (.cols .cell .cell)))], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols (.cols .cell (.cols .cell (.rows .cell .cell))) .cell))))], []),
  ([(1, .cols (.cols .cell .cell) (.cols .cell .cell))], [(6351817, 1050465859, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))], []),
  ([(1, .cols .cell .cell)], []),
  ([(1, .cols .cell (.cols (.cols .cell (.cols .cell (.cols (.cols (.rows .cell (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) .cell)) .cell)
  .cell))) .cell))], [(7302006, 1056207766, 0)]),
  ([], [(7596834, 1058691378, 0)]),
  ([(1, .cols .cell (.cols (.cols .cell .cell) .cell))], []),
  ([], [(8022821, 1059069010, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) .cell)], [])]

theorem run8_41Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 9 33 11 7 7 231423 0 8 3 256 27135 27647 [(0, 1), (1, 1), (1, 2), (2,
  2), (2, 3), (2, 4), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9)] [(9, 1)] run8_41Hard run8_41Cuts 16 32 = true := by decide +kernel

theorem run8_41Table : hardAll true 72 0 run8_41Hard = true := by decide +kernel

theorem run8_41Codes : codes true 72 0 run8_41Cuts = true := by decide +kernel

def run8_42Hard : List Nat := []

def run8_42Cuts : Marks := [([(1, .cols (.cols (.cols (.cols .cell (.cols (.cols (.rows (.cols (.rows (.cols (.rows .cell .cell) .cell) .cell) .cell) .cell) (.rows .cell .cell))
  (.cols (.rows (.cols (.rows .cell .cell) (.rows (.cols (.rows .cell .cell) (.rows .cell .cell)) .cell)) (.cols .cell (.rows (.cols (.rows .cell
  .cell) .cell) .cell))) (.rows (.cols (.rows (.cols (.rows (.cols .cell .gone) .cell) (.rows (.cols .cell .cell) (.cols .cell .cell))) (.cols .cell
  (.rows .cell .cell))) (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols (.rows (.cols .cell .cell) .cell) (.rows .cell (.cols .cell
  .cell))))) (.cols (.rows .cell .cell) (.rows (.cols (.rows .cell .cell) (.rows .cell .cell)) .cell)))))) (.cols (.cols (.cols (.rows (.cols (.rows
  .cell (.cols (.rows .cell (.cols .cell .cell)) .cell)) .cell) (.cols (.rows (.cols (.rows (.cols .cell .cell) .cell) (.rows (.cols .cell .cell)
  (.cols .cell .cell))) (.cols .cell (.rows .cell .cell))) (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols (.rows (.cols .cell .cell)
  .cell) (.rows .cell (.cols .gone .cell)))))) (.rows (.cols .cell .cell) (.cols (.rows (.cols .cell .cell) (.cols (.rows .cell .cell) .cell))
  .cell))) (.cols (.rows (.cols (.rows .cell (.cols .cell (.rows .cell .cell))) .cell) .cell) (.rows .cell (.cols (.rows (.cols .cell .cell) .cell)
  .cell)))) (.cols (.cols .cell .cell) .cell))) (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell .cell) .cell))], [(4221984, 1023882060, 0),
  (4222008, 3089850102, 0), (4254767, 1014326694, 0), (4254778, 3110255053, 0), (4287717, 3195517311, 0), (4353087, 974866342, 0), (4451394,
  998673492, 0), (4451397, 3095228829, 0), (4451734, 3204420950, 0)])]

theorem run8_42Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 7 33 11 7 7 231423 0 8 3 256 27647 28159 [(0, 0), (0, 1), (1, 1), (1,
  2), (2, 2), (2, 3), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7)] [(9, 1)] run8_42Hard run8_42Cuts 16 17 = true := by decide +kernel

theorem run8_42Table : hardAll true 72 0 run8_42Hard = true := by decide +kernel

theorem run8_42Codes : codes true 72 0 run8_42Cuts = true := by decide +kernel

def run8_43Hard : List Nat := []

def run8_43Cuts : Marks := [([(1, .cols (.cols (.cols (.cols .cell (.cols (.cols (.rows .cell .cell) .cell) (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) (.rows (.cols
  .cell (.rows .cell .cell)) .cell)))) (.cols (.cols (.cols (.rows (.cols (.rows (.cols (.rows .cell .cell) .cell) .cell) (.rows (.cols (.rows (.cols
  .cell .cell) .cell) (.rows .cell .cell)) .cell)) .cell) (.rows (.cols (.rows (.cols (.rows (.cols .cell .cell) .cell) (.rows .cell (.cols .cell
  .cell))) (.cols (.rows .cell .cell) (.rows (.cols .cell .cell) .cell))) (.rows (.cols .cell .cell) (.cols (.rows (.cols .cell .cell) (.cols .cell
  .cell)) (.rows .cell (.cols .cell .cell))))) (.cols (.rows .cell .cell) (.rows (.cols (.rows .cell .cell) (.rows (.cols .cell .gone) .cell))
  .cell)))) (.cols (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols (.rows (.cols (.rows (.cols .cell .cell) (.cols .cell .cell)) (.rows
  .cell (.cols .cell .cell))) (.cols (.rows .cell .cell) (.rows (.cols .cell .cell) .cell))) (.rows (.cols .cell .cell) (.cols (.rows .cell (.cols
  .cell .cell)) .cell)))) (.rows (.cols .cell .cell) (.cols (.rows .cell .cell) .cell)))) (.cols (.cols (.rows (.cols .cell (.rows .cell .cell))
  (.cols .cell .cell)) .cell) (.cols (.rows .cell (.cols .cell .cell)) .cell)))) (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) (.cols .cell
  (.cols .cell (.rows (.cols .cell (.rows .cell .cell)) .cell)))))) (.cols (.cols .cell .cell) (.cols .cell .cell)))], [(4615241, 1004975023, 0),
  (4615246, 949966870, 0), (4648016, 3109129262, 0), (4680733, 1033181968, 0)])]

theorem run8_43Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 6 33 11 7 7 231423 0 8 3 256 27647 28159 [(0, 0), (0, 1), (1, 1), (1,
  2), (2, 2), (2, 3), (3, 3), (3, 4), (3, 5), (3, 6)] [(9, 1)] run8_43Hard run8_43Cuts 17 18 = true := by decide +kernel

theorem run8_43Table : hardAll true 72 0 run8_43Hard = true := by decide +kernel

theorem run8_43Codes : codes true 72 0 run8_43Cuts = true := by decide +kernel

def run8_44Hard : List Nat := []

def run8_44Cuts : Marks := [([(1, .cols (.cols (.cols (.cols .cell (.cols .cell (.cols (.rows (.cols (.rows .cell .cell) .cell) .cell) .cell))) (.cols (.cols (.cols (.rows
  (.cols .cell (.rows .cell .cell)) .cell) (.rows .cell .cell)) (.cols (.rows (.cols (.rows .cell .cell) (.rows (.cols (.rows (.cols .cell .cell)
  .cell) (.rows (.cols .cell .cell) .cell)) (.cols .cell .cell))) (.cols (.rows .cell .cell) (.rows .cell .cell))) (.rows (.cols (.rows (.cols (.rows
  .cell (.cols .gone .cell)) .cell) (.cols (.rows .cell .cell) (.rows (.cols .cell .cell) .cell))) (.rows (.cols .cell (.rows .cell .cell)) (.cols
  (.rows .cell (.cols .cell .cell)) (.rows .cell .cell)))) (.cols (.rows (.cols .cell .cell) (.cols .cell (.rows .cell .cell))) (.rows (.cols (.rows
  .cell (.cols .cell .cell)) (.rows (.cols .cell .cell) (.cols .cell .gone))) (.cols .cell (.rows .cell (.cols .cell .cell)))))))) (.cols (.cols
  (.rows (.cols .cell .cell) (.cols (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols (.rows (.cols .cell .cell) .cell) (.rows .cell
  (.cols .cell .cell)))) (.rows .cell (.cols .cell .cell)))) (.rows .cell (.cols .cell .cell))) (.cols .cell .cell)))) (.cols (.cols (.cols (.cols
  .cell .cell) .cell) .cell) (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols .cell (.cols (.cols .cell .cell) .cell))))], [(4779095,
  928389943, 0), (4877608, 3197622311, 0), (4910174, 953463324, 0), (4942945, 3134735903, 0)])]

theorem run8_44Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 6 33 11 7 7 231423 0 8 3 256 27647 28159 [(0, 0), (0, 1), (1, 1), (1,
  2), (2, 2), (2, 3), (3, 3), (3, 4), (3, 5), (3, 6)] [(9, 1)] run8_44Hard run8_44Cuts 18 19 = true := by decide +kernel

theorem run8_44Table : hardAll true 72 0 run8_44Hard = true := by decide +kernel

theorem run8_44Codes : codes true 72 0 run8_44Cuts = true := by decide +kernel

def run8_45Hard : List Nat := []

def run8_45Cuts : Marks := [([(1, .cols (.cols (.cols (.cols .cell (.cols (.cols .cell (.rows .cell .cell)) .cell)) (.cols (.cols (.cols .cell (.rows .cell .cell)) (.cols (.rows
  .cell (.cols .cell (.rows (.cols (.rows .cell .cell) .cell) .cell))) (.rows (.cols (.rows .cell .cell) (.rows (.cols .cell .cell) .cell)) .cell)))
  (.cols (.cols (.rows (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) (.rows (.cols (.rows (.cols .cell .cell) .cell) (.rows (.cols .cell
  .cell) (.cols .gone .cell))) (.cols .cell (.rows (.cols .cell .cell) .cell)))) (.cols .cell (.rows (.cols (.rows .cell .cell) .cell) .cell))) (.rows
  (.cols (.rows (.cols .cell .cell) (.cols (.rows (.cols .cell .cell) (.cols .cell .cell)) (.rows (.cols .cell .cell) (.cols .cell .cell)))) (.rows
  .cell (.cols .cell .cell))) (.cols (.rows (.cols (.rows .cell .cell) (.rows .cell .cell)) (.cols .cell (.rows .cell .cell))) (.rows (.cols (.rows
  (.cols .cell .cell) (.cols .cell .gone)) (.rows (.cols .cell .cell) (.cols .cell .cell))) (.cols (.rows .cell .cell) (.rows (.cols .cell .cell)
  (.cols .cell .cell))))))) (.cols (.rows (.cols .cell .cell) (.cols (.rows (.cols .cell .cell) (.cols (.rows .cell (.cols .cell .cell)) (.rows .cell
  (.cols .cell .cell)))) (.rows (.cols .cell .cell) (.cols (.rows .cell (.cols .cell .cell)) .cell)))) (.rows .cell (.cols (.rows .cell .cell)
  .cell)))))) (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell (.rows .cell (.cols .cell (.rows .cell .cell))))) (.cols .cell (.cols .cell (.rows
  (.cols (.rows .cell .cell) .cell) .cell)))) (.cols (.cols .cell (.cols .cell .cell)) .cell))) (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell
  .cell)))], [(5008484, 3128773774, 0), (5008768, 3201837037, 0), (5041253, 948865769, 0), (5041254, 3132057691, 0), (5172332, 3098802597, 0)])]

theorem run8_45Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 6 33 11 7 7 231423 0 8 3 256 27647 28159 [(0, 0), (0, 1), (1, 1), (1,
  2), (2, 2), (2, 3), (3, 3), (3, 4), (3, 5), (3, 6)] [(9, 1)] run8_45Hard run8_45Cuts 19 20 = true := by decide +kernel

theorem run8_45Table : hardAll true 72 0 run8_45Hard = true := by decide +kernel

theorem run8_45Codes : codes true 72 0 run8_45Cuts = true := by decide +kernel

def run8_46Hard : List Nat := []

def run8_46Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.cols .cell (.cols .cell (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) .cell))) .cell) (.cols (.cols .cell
  (.cols .cell .cell)) (.cols (.cols (.rows (.cols .cell (.rows (.cols .cell .cell) .cell)) .cell) (.rows (.cols .cell (.rows .cell (.cols .cell
  .cell))) .cell)) (.cols (.rows (.cols (.rows (.cols (.rows (.cols .cell .cell) .cell) (.rows (.cols .gone .cell) .cell)) (.cols .cell (.rows .cell
  .cell))) (.rows (.cols (.rows (.cols .cell .cell) (.cols .cell .cell)) .cell) (.cols (.rows (.cols .cell .cell) .cell) (.rows (.cols .cell .cell)
  (.cols .cell .cell))))) (.cols (.rows .cell .cell) (.rows (.cols (.rows .cell .cell) (.rows .cell .cell)) (.cols (.rows .cell .cell) (.rows .cell
  .cell))))) (.rows (.cols (.rows (.cols .cell (.rows .cell (.cols .cell .cell))) (.cols (.rows .cell (.cols .cell .cell)) .cell)) (.rows .cell (.cols
  .cell .cell))) (.cols (.rows (.cols (.rows (.cols .cell .cell) .cell) (.rows (.cols .cell .cell) (.cols .cell .cell))) (.cols .cell (.rows .cell
  .cell))) (.rows (.cols (.rows .cell .cell) .cell) (.cols (.rows (.cols .cell .cell) .cell) (.rows .cell (.cols .cell .cell)))))))))) (.cols (.cols
  (.cols (.cols (.rows (.cols .cell .cell) (.cols (.rows .cell (.cols (.rows .cell .cell) .cell)) (.rows (.cols .cell (.rows .cell .cell)) (.cols
  (.rows .cell (.cols .cell .cell)) .cell)))) (.rows (.cols .cell (.rows .cell (.cols .cell (.rows .cell .cell)))) .cell)) (.cols .cell (.rows .cell
  (.cols .cell .cell)))) (.cols (.cols .cell .cell) (.cols .cell (.rows .cell .cell)))) (.cols (.cols (.cols .cell (.rows (.cols .cell (.rows (.cols
  .cell .cell) .cell)) (.cols (.rows .cell .cell) .cell))) .cell) .cell))) (.cols (.cols .cell .cell) .cell))], [(5270637, 1002136241, 0), (5270641,
  949690143, 0), (5270642, 3132059612, 0), (5336298, 3190685703, 0), (5368952, 3140382055, 0), (5369071, 3191022096, 0), (5401687, 1027411106, 0),
  (5467260, 3131020151, 0), (5467261, 3140270844, 0), (5500029, 3113279180, 0)])]

theorem run8_46Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 7 33 11 7 7 231423 0 8 3 256 27647 28159 [(0, 0), (0, 1), (1, 1), (1,
  2), (2, 2), (2, 3), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7)] [(9, 1)] run8_46Hard run8_46Cuts 20 21 = true := by decide +kernel

theorem run8_46Table : hardAll true 72 0 run8_46Hard = true := by decide +kernel

theorem run8_46Codes : codes true 72 0 run8_46Cuts = true := by decide +kernel

def run8_47Hard : List Nat := []

def run8_47Cuts : Marks := [([(1, .cols (.cols (.cols .cell (.cols .cell (.cols (.cols .cell (.rows .cell .cell)) (.cols (.rows (.cols .cell .cell) (.cols .cell (.rows .cell
  .cell))) (.rows (.cols (.rows .cell .cell) (.rows (.cols .cell (.rows .cell .cell)) .cell)) .cell))))) (.cols (.cols (.cols (.cols (.rows (.cols
  (.rows (.cols (.rows (.cols .cell .cell) (.cols .cell .cell)) (.rows .cell (.cols .cell .cell))) (.cols (.rows .cell .cell) (.rows (.cols .cell
  .cell) .cell))) (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols (.rows (.cols .cell .cell) (.cols .cell .cell)) (.rows (.cols .cell
  .cell) (.cols .cell .cell))))) (.cols (.rows (.cols .cell (.rows .cell .cell)) (.cols .cell (.rows .cell .cell))) (.rows (.cols (.rows .cell .cell)
  (.rows (.cols .gone .cell) .cell)) .cell))) (.rows (.cols (.rows .cell (.cols (.rows .cell .cell) .cell)) .cell) (.cols (.rows (.cols (.rows .cell
  (.cols .cell .cell)) (.rows .cell (.cols .cell .cell))) (.cols (.rows .cell .cell) (.rows (.cols .cell .cell) (.cols .cell .gone)))) (.rows (.cols
  .cell .cell) (.cols (.rows .cell (.cols .cell .cell)) .cell))))) (.cols (.rows (.cols .cell (.rows (.cols .cell (.rows (.cols .cell .cell) .cell))
  .cell)) (.cols .cell .cell)) (.rows (.cols .cell (.rows .cell .cell)) .cell))) (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell .cell)
  .cell))) (.cols (.cols .cell (.cols .cell .cell)) .cell))], [(5565530, 1029450745, 0), (5565567, 986717417, 0), (5598348, 3161369623, 0), (5598425,
  3187737336, 0), (5663877, 949583604, 0), (5696721, 3185290815, 0), (5729416, 971772604, 0), (5762160, 1024899015, 0), (5762186, 3098500183, 0)])]

theorem run8_47Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 7 33 11 7 7 231423 0 8 3 256 27647 28159 [(0, 0), (0, 1), (1, 1), (1,
  2), (2, 2), (2, 3), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7)] [(9, 1)] run8_47Hard run8_47Cuts 21 22 = true := by decide +kernel

theorem run8_47Table : hardAll true 72 0 run8_47Hard = true := by decide +kernel

theorem run8_47Codes : codes true 72 0 run8_47Cuts = true := by decide +kernel

def run8_48Hard : List Nat := [5926034]

def run8_48Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell (.cols (.rows (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) .cell) .cell)
  .cell))) (.cols .cell (.cols .cell (.cols (.rows .cell .cell) (.rows (.cols .cell (.rows .cell .cell)) .cell))))) (.cols (.cols (.cols (.cols (.rows
  (.cols (.rows .cell .cell) (.rows .cell .cell)) .cell) (.rows (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) (.rows (.cols (.rows (.cols
  .cell .cell) .cell) (.rows .cell (.cols .cell .cell))) (.cols .cell (.rows .cell .cell)))) (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell)
  (.rows (.cols .cell (.rows .cell .cell)) .cell)))) (.cols (.rows (.cols (.rows (.cols .cell .cell) (.cols (.rows (.cols .cell .cell) .cell) (.rows
  .cell (.cols .cell .cell)))) (.rows .cell (.cols .cell .cell))) (.cols (.rows (.cols (.rows .cell .cell) (.rows (.cols .cell .gone) .cell)) .cell)
  (.rows (.cols (.rows (.cols .cell .cell) (.cols .cell .cell)) (.rows .cell (.cols .cell .cell))) (.cols (.rows .cell .cell) (.rows (.cols .cell
  .cell) .cell))))) (.rows (.cols .cell .cell) (.cols (.rows (.cols .cell .cell) (.cols (.rows .cell (.cols .cell .cell)) .cell)) .cell)))) (.cols
  (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols .cell .cell))) (.cols (.cols (.cols .cell (.rows .cell (.cols .cell .cell))) .cell) (.cols
  .cell .cell)))) (.cols (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols .cell .cell)) .cell)) (.cols .cell (.cols (.cols (.cols .cell .cell)
  .cell) .cell))))], [(5794908, 1032434501, 0), (5860494, 982749809, 0), (5893264, 974386154, 0), (5893268, 3148406883, 0), (5958803, 979286611, 0),
  (6024343, 3114870422, 0)])]

theorem run8_48Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 6 33 11 7 7 231423 0 8 3 256 27647 28159 [(0, 0), (0, 1), (1, 1), (1,
  2), (2, 2), (2, 3), (3, 3), (3, 4), (3, 5), (3, 6)] [(9, 1)] run8_48Hard run8_48Cuts 22 23 = true := by decide +kernel

theorem run8_48Table : hardAll true 72 0 run8_48Hard = true := by decide +kernel

theorem run8_48Codes : codes true 72 0 run8_48Cuts = true := by decide +kernel

def run8_49Hard : List Nat := []

def run8_49Cuts : Marks := [([(1, .cols (.cols (.cols (.cols .cell .cell) (.cols .cell (.cols (.cols (.rows .cell .cell) .cell) (.cols (.rows (.cols (.rows (.cols .cell .cell)
  .cell) .cell) (.cols .cell (.rows .cell (.cols .cell .cell)))) .cell)))) (.cols (.cols (.cols (.cols (.rows .cell (.cols .cell .cell)) (.rows .cell
  .cell)) (.cols (.rows (.cols .cell (.rows (.cols .cell .cell) .cell)) (.cols .cell (.rows .cell .cell))) (.rows (.cols (.rows (.cols (.rows .cell
  .cell) (.rows (.cols .cell .cell) (.cols .cell .gone))) (.cols .cell (.rows .cell .cell))) (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell)
  (.cols (.rows (.cols .cell .cell) .cell) (.rows (.cols .cell .cell) (.cols .gone .cell))))) (.cols (.rows .cell .cell) (.rows (.cols .cell (.rows
  .cell .cell)) (.cols .cell (.rows .cell (.cols .cell .cell)))))))) (.cols (.cols (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols
  (.rows (.cols (.rows (.cols .cell .cell) (.cols .cell .cell)) (.rows .cell (.cols .cell .cell))) (.cols (.rows .cell .cell) (.rows (.cols .cell
  .cell) .cell))) (.rows (.cols .cell .cell) (.cols (.rows .cell (.cols .cell .cell)) .cell)))) (.rows (.cols .cell .cell) (.cols (.rows .cell .cell)
  (.rows .cell (.cols (.rows .cell .cell) .cell))))) (.cols .cell (.rows (.cols .cell .cell) .cell)))) (.cols (.cols (.cols (.rows .cell .cell) .cell)
  (.cols .cell .cell)) (.cols (.cols .cell (.rows (.cols (.rows .cell .cell) .cell) .cell)) .cell)))) (.cols (.cols (.cols .cell (.cols .cell .cell))
  .cell) (.cols (.cols .cell .cell) .cell)))], [(6057068, 1031871499, 0), (6089882, 3099376945, 0), (6155421, 955658194, 0), (6253692, 1029496908, 0),
  (6286793, 3202674083, 0)])]

theorem run8_49Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 6 33 11 7 7 231423 0 8 3 256 27647 28159 [(0, 0), (0, 1), (1, 1), (1,
  2), (2, 2), (2, 3), (3, 3), (3, 4), (3, 5), (3, 6)] [(9, 1)] run8_49Hard run8_49Cuts 23 24 = true := by decide +kernel

theorem run8_49Table : hardAll true 72 0 run8_49Hard = true := by decide +kernel

theorem run8_49Codes : codes true 72 0 run8_49Cuts = true := by decide +kernel

def run8_50Hard : List Nat := []

def run8_50Cuts : Marks := [([(1, .cols (.cols (.cols .cell (.cols .cell (.cols .cell (.cols (.rows (.cols .cell .cell) .cell) .cell)))) (.cols (.cols (.cols (.cols .cell (.rows
  (.cols .cell .cell) .cell)) (.cols (.rows .cell .cell) (.rows (.cols .cell (.rows .cell .cell)) (.cols .cell (.rows .cell .cell))))) (.cols (.cols
  (.rows (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) (.rows (.cols (.rows .cell .cell) (.rows (.cols .cell .cell) (.cols .cell .cell)))
  (.cols .cell (.rows .cell .cell)))) (.cols .cell (.rows .cell .cell))) (.rows (.cols (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols
  (.rows (.cols .cell .gone) .cell) (.rows (.cols .cell .cell) (.cols .cell .cell)))) (.rows (.cols .cell .cell) (.cols (.rows .cell .cell) .cell)))
  (.cols (.rows (.cols .cell (.rows .cell .cell)) (.cols (.rows .cell .cell) .cell)) (.rows (.cols (.rows (.cols .gone .cell) .cell) (.rows .cell
  (.cols .cell .cell))) (.cols (.rows .cell .cell) (.rows (.cols .cell .gone) .cell)))))) (.cols (.rows (.cols (.rows .cell .cell) (.rows (.cols .cell
  .cell) .cell)) (.cols (.rows (.cols .cell .cell) (.cols (.rows (.cols .cell .cell) (.cols .cell .cell)) .cell)) (.rows .cell (.cols (.rows .cell
  (.cols .cell .cell)) .cell)))) (.rows .cell (.cols .cell .cell))))) (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) .cell))))
  (.cols (.cols (.cols .cell .cell) (.cols .cell (.cols (.cols .cell .cell) .cell))) (.cols (.cols .cell .cell) .cell)))], [(6352039, 3126787353, 0),
  (6352041, 3144984708, 0), (6384807, 984824439, 0), (6384808, 3097123867, 0), (6417721, 3193554462, 0), (6450222, 1043628644, 0), (6450347,
  934573714, 0), (6450378, 3174576391, 0), (6483117, 3123546188, 0), (6515731, 1046408813, 0), (6515886, 952212141, 0), (6548655, 979142418, 0)])]

theorem run8_50Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 6 33 11 7 7 231423 0 8 3 256 27647 28159 [(0, 0), (0, 1), (1, 1), (1,
  2), (2, 2), (2, 3), (3, 3), (3, 4), (3, 5), (3, 6)] [(9, 1)] run8_50Hard run8_50Cuts 24 25 = true := by decide +kernel

theorem run8_50Table : hardAll true 72 0 run8_50Hard = true := by decide +kernel

theorem run8_50Codes : codes true 72 0 run8_50Cuts = true := by decide +kernel

def run8_51Hard : List Nat := [6614137]

def run8_51Cuts : Marks := [([(1, .cols (.cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))) (.cols (.cols (.cols .cell (.cols .cell (.rows .cell (.cols .cell
  (.rows .cell .cell))))) (.cols (.cols (.rows .cell .cell) (.rows (.cols .cell (.rows .cell .cell)) (.cols .cell (.rows .cell (.cols .cell .cell)))))
  (.cols (.rows (.cols (.rows (.cols (.rows (.cols .cell .cell) .cell) (.rows (.cols .cell .cell) .cell)) (.cols .cell (.rows .cell .cell))) (.rows
  (.cols (.rows .cell (.cols .cell .cell)) (.rows .cell (.cols .cell .cell))) (.cols (.rows (.cols .cell .cell) .cell) (.rows (.cols .cell .cell)
  (.cols .cell .cell))))) (.cols (.rows .cell .cell) (.rows (.cols .cell (.rows (.cols .cell .cell) .cell)) .cell))) (.rows (.cols (.rows .cell (.cols
  (.rows .cell (.cols .cell .cell)) .cell)) (.rows .cell (.cols .cell .cell))) (.cols (.rows (.cols (.rows (.cols .cell .cell) .cell) (.rows .cell
  (.cols .cell .cell))) (.cols (.rows .cell .cell) (.rows (.cols .cell .cell) .cell))) (.rows (.cols .cell .cell) (.cols (.rows (.cols .cell .cell)
  (.cols .cell .cell)) .cell))))))) (.cols (.cols (.cols (.rows .cell (.cols (.rows .cell (.cols .cell .cell)) .cell)) (.rows (.cols .cell .cell)
  .cell)) (.cols .cell .cell)) (.cols .cell (.cols .cell (.rows .cell .cell)))))) (.cols (.cols (.cols .cell .cell) .cell) .cell))], [(6581425,
  957462762, 0), (6614195, 3121970336, 0), (6646964, 959020126, 0), (6745275, 3143880951, 0), (6778034, 1010835408, 0), (6778244, 3197889575, 0)])]

theorem run8_51Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 7 33 11 7 7 231423 0 8 3 256 27647 28159 [(0, 0), (0, 1), (1, 1), (1,
  2), (2, 2), (2, 3), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7)] [(9, 1)] run8_51Hard run8_51Cuts 25 26 = true := by decide +kernel

theorem run8_51Table : hardAll true 72 0 run8_51Hard = true := by decide +kernel

theorem run8_51Codes : codes true 72 0 run8_51Cuts = true := by decide +kernel

def run8_52Hard : List Nat := [7040198]

def run8_52Cuts : Marks := [([(1, .cols (.cols (.cols .cell (.cols .cell (.cols (.cols (.rows (.cols .cell (.rows (.cols .cell (.rows .cell .cell)) .cell)) .cell) .cell)
  .cell))) (.cols (.cols (.cols .cell (.cols .cell (.rows .cell .cell))) (.cols (.cols .cell (.rows (.cols .cell (.rows .cell .cell)) (.cols .cell
  (.rows (.cols (.rows .cell .cell) .cell) .cell)))) (.cols (.rows .cell .cell) (.rows (.cols (.rows (.cols .cell (.rows .cell (.cols .cell .cell)))
  .cell) (.rows (.cols (.rows .cell .cell) (.rows (.cols .gone .cell) (.cols .cell .cell))) (.cols (.rows .cell .cell) (.rows .cell .cell)))) (.cols
  .cell (.rows .cell .cell)))))) (.cols (.cols (.cols (.rows (.cols (.rows (.cols (.rows (.cols .cell .cell) (.cols .cell .cell)) .cell) (.cols (.rows
  (.cols .cell .gone) .cell) (.rows (.cols .cell .cell) (.cols .cell .cell)))) (.rows (.cols .cell .cell) (.cols (.rows .cell (.cols .cell .cell))
  (.rows .cell (.cols .cell .cell))))) (.cols (.rows (.cols .cell (.rows .cell .cell)) (.cols .cell (.rows .cell (.cols .cell .cell)))) (.rows (.cols
  (.rows (.cols .gone .cell) .cell) (.rows .cell (.cols .cell .cell))) (.cols .cell (.rows (.cols .cell .cell) .cell))))) (.rows (.cols (.rows .cell
  .cell) .cell) (.cols (.rows (.cols .cell .cell) (.cols (.rows (.cols .cell .cell) (.cols .cell .cell)) .cell)) (.rows .cell (.cols .cell .cell)))))
  (.cols (.rows .cell (.cols .cell .cell)) (.rows .cell .cell))) (.cols (.cols (.rows .cell (.cols (.rows .cell (.cols .cell .cell)) .cell)) .cell)
  .cell)))) (.cols (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell) (.cols .cell .cell)))], [(6843581, 951513712, 0), (6876350,
  978106287, 0), (6909120, 931259477, 0), (6909178, 3182337431, 0), (6941890, 3125174061, 0), (6974659, 3097933273, 0), (6974664, 3153157598, 0),
  (7007690, 3201120839, 0), (7040183, 1018231750, 0), (7040197, 983899571, 0)])]

theorem run8_52Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 6 33 11 7 7 231423 0 8 3 256 27647 28159 [(0, 0), (0, 1), (1, 1), (1,
  2), (2, 2), (2, 3), (3, 3), (3, 4), (3, 5), (3, 6)] [(9, 1)] run8_52Hard run8_52Cuts 26 27 = true := by decide +kernel

theorem run8_52Table : hardAll true 72 0 run8_52Hard = true := by decide +kernel

theorem run8_52Codes : codes true 72 0 run8_52Cuts = true := by decide +kernel

def run8_53Hard : List Nat := []

def run8_53Cuts : Marks := [([(1, .cols (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols .cell (.cols .cell (.rows .cell .cell)))) (.cols (.cols (.cols (.rows (.cols (.rows
  .cell .cell) (.rows .cell .cell)) (.cols (.rows .cell .cell) .cell)) (.rows (.cols (.rows (.cols (.rows .cell .cell) (.rows (.cols .cell .cell)
  (.cols .cell .cell))) (.cols .cell .cell)) (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols (.rows (.cols .cell .cell) .cell) (.rows
  .cell (.cols .cell .cell))))) (.cols (.rows (.cols (.rows .cell .cell) .cell) .cell) (.rows (.cols .cell (.rows .cell .cell)) .cell)))) (.cols
  (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols (.rows (.cols (.rows (.cols .cell .cell) (.cols .cell .gone)) (.rows .cell (.cols
  .cell .cell))) (.cols (.rows .cell .cell) (.rows (.cols .cell .cell) .cell))) (.rows (.cols (.rows .cell .cell) .cell) (.cols (.rows .cell (.cols
  .cell .cell)) (.rows .cell .cell))))) (.rows (.cols (.rows .cell (.cols (.rows .cell (.cols .cell .cell)) .cell)) .cell) (.cols (.rows .cell .cell)
  .cell)))) (.cols (.cols (.rows .cell (.cols (.rows .cell .cell) .cell)) .cell) (.cols (.rows .cell (.cols .cell .cell)) .cell))))) (.cols (.cols
  (.cols .cell .cell) .cell) (.cols .cell .cell)))], [(7171277, 3137383765, 0), (7204045, 957399171, 0), (7269584, 3094792150, 0), (7269633,
  3180613431, 0), (7302565, 3198498058, 0), (7335122, 983268518, 0), (7335123, 3113342551, 0), (7335171, 3180453680, 0), (7335247, 3191781911, 0)])]

theorem run8_53Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 6 33 11 7 7 231423 0 8 3 256 27647 28159 [(0, 0), (0, 1), (1, 1), (1,
  2), (2, 2), (2, 3), (3, 3), (3, 4), (3, 5), (3, 6)] [(9, 1)] run8_53Hard run8_53Cuts 27 28 = true := by decide +kernel

theorem run8_53Table : hardAll true 72 0 run8_53Hard = true := by decide +kernel

theorem run8_53Codes : codes true 72 0 run8_53Cuts = true := by decide +kernel

def run8_54Hard : List Nat := []

def run8_54Cuts : Marks := [([(1, .cols (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell (.cols (.cols .cell (.rows (.cols (.rows (.cols (.rows .cell .cell) .cell)
  .cell) .cell) .cell)) .cell)) (.cols (.cols (.cols (.rows .cell (.cols (.rows .cell .cell) .cell)) (.rows (.cols .cell (.rows (.cols .cell (.rows
  .cell .cell)) .cell)) (.cols (.rows .cell (.cols (.rows .cell .cell) .cell)) .cell))) (.cols (.rows (.cols (.rows .cell .cell) (.rows (.cols (.rows
  (.cols .cell .cell) (.cols .cell .cell)) (.rows (.cols .cell .cell) (.cols .cell .cell))) (.cols .cell (.rows .cell .cell)))) (.cols .cell (.rows
  .cell (.cols .cell (.rows .cell .cell))))) (.rows (.cols (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols (.rows (.cols .gone .cell)
  .cell) (.rows .cell (.cols .cell .cell)))) (.rows .cell (.cols (.rows .cell (.cols .cell .cell)) .cell))) (.cols (.rows (.cols (.rows .cell .cell)
  (.rows (.cols .cell .cell) (.cols .cell .cell))) .cell) (.rows (.cols (.rows (.cols .cell .cell) (.cols .cell .cell)) (.rows (.cols .cell .cell)
  .cell)) (.cols (.rows (.cols .cell .cell) .cell) (.rows (.cols .cell .cell) (.cols .cell .gone)))))))) (.cols (.cols (.rows (.cols .cell .cell)
  (.cols (.rows (.cols .cell .cell) (.cols (.rows .cell (.cols .cell .cell)) (.rows .cell .cell))) .cell)) (.rows (.cols .cell (.rows (.cols (.rows
  .cell (.cols .cell .cell)) .cell) .cell)) (.cols .cell .cell))) (.cols (.rows .cell .cell) (.rows .cell (.cols .cell .cell))))))) (.cols (.cols
  (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)) .cell) (.cols (.cols .cell (.cols .cell .cell)) .cell)))], [(7400661, 980947181, 0),
  (7433431, 951151075, 0), (7466201, 3125635657, 0), (7597278, 952428582, 0)])]

theorem run8_54Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 6 33 11 7 7 231423 0 8 3 256 27647 28159 [(0, 0), (0, 1), (1, 1), (1,
  2), (2, 2), (2, 3), (3, 3), (3, 4), (3, 5), (3, 6)] [(9, 1)] run8_54Hard run8_54Cuts 28 29 = true := by decide +kernel

theorem run8_54Table : hardAll true 72 0 run8_54Hard = true := by decide +kernel

theorem run8_54Codes : codes true 72 0 run8_54Cuts = true := by decide +kernel

def run8_55Hard : List Nat := [7761125]

def run8_55Cuts : Marks := [([(1, .cols (.cols .cell (.cols .cell (.cols (.cols (.cols .cell (.rows .cell .cell)) (.cols (.rows (.cols .cell .cell) .cell) (.rows (.cols (.rows
  .cell .cell) (.rows (.cols .cell (.rows (.cols .cell .cell) .cell)) .cell)) .cell))) (.cols (.cols (.rows (.cols (.rows (.cols (.rows (.cols .cell
  .cell) .cell) (.rows .cell (.cols .cell .cell))) (.cols .cell (.rows (.cols .cell .cell) .cell))) (.rows (.cols (.rows .cell (.cols .cell .cell))
  .cell) (.cols (.rows (.cols .cell .cell) (.cols .cell .cell)) .cell))) (.cols (.rows .cell .cell) (.rows (.cols (.rows .cell .cell) (.rows (.cols
  .gone .cell) .cell)) (.cols (.rows .cell .cell) (.rows .cell .cell))))) (.rows (.cols (.rows .cell (.cols (.rows .cell .cell) .cell)) .cell) (.cols
  (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols (.rows (.cols .cell .cell) .cell) (.rows (.cols .cell .cell) (.cols .cell .cell))))
  (.rows .cell (.cols (.rows .cell (.cols .cell .cell)) .cell))))) (.cols (.rows (.cols .cell .cell) (.cols .cell .cell)) .cell))))) (.cols (.cols
  (.cols (.cols (.cols (.rows (.cols .cell .cell) .cell) .cell) .cell) .cell) (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols .cell .cell)))],
  [(7662816, 983714817, 0), (7695714, 3192228046, 0), (7728336, 1022088566, 0), (7793908, 3164954702, 0), (7859433, 956865418, 0), (7859435,
  3141082857, 0)])]

theorem run8_55Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 7 33 11 7 7 231423 0 8 3 256 27647 28159 [(0, 0), (0, 1), (1, 1), (1,
  2), (2, 2), (2, 3), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7)] [(9, 1)] run8_55Hard run8_55Cuts 29 30 = true := by decide +kernel

theorem run8_55Table : hardAll true 72 0 run8_55Hard = true := by decide +kernel

theorem run8_55Codes : codes true 72 0 run8_55Cuts = true := by decide +kernel

end AsIf.Digamma
