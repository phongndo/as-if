import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run19, run20, run21. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run19_12Hard : List Nat := []

def run19_12Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [(6504914, 1101701224, 13)]),
  ([], [(6594351, 3221410092, 0)]),
  ([], []),
  ([], [(6701103, 3221380315, 0)]),
  ([], [(6797087, 3221353720, 0)])]

theorem run19_12Sweep : Plane.slim ⟨100, 105, 190, 106, 6, 4, 245, byParts⟩ 6 0 33 6 6 6 65520 0 19 12 524288 1 16 [(12, 0)] [(0, 15)] run19_12Hard
  run19_12Cuts 96 104 = true := by decide +kernel

theorem run19_12Table : hardAll true 83 0 run19_12Hard = true := by decide +kernel

theorem run19_12Codes : codes true 83 0 run19_12Cuts = true := by decide +kernel

def run19_13Hard : List Nat := []

def run19_13Cuts : Marks := [([], []),
  ([], [(6905877, 1098770872, 9)]),
  ([], []),
  ([], []),
  ([], [(7121718, 1097948954, 8)]),
  ([], []),
  ([], [(7218254, 1086757079, 0)]),
  ([], [])]

theorem run19_13Sweep : Plane.slim ⟨100, 105, 190, 106, 6, 4, 245, byParts⟩ 6 0 33 6 6 6 65520 0 19 12 524288 1 15 [(12, 0)] [(0, 14)] run19_13Hard
  run19_13Cuts 104 112 = true := by decide +kernel

theorem run19_13Table : hardAll true 83 0 run19_13Hard = true := by decide +kernel

theorem run19_13Codes : codes true 83 0 run19_13Cuts = true := by decide +kernel

def run19_14Hard : List Nat := []

def run19_14Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7095007, 3221272231, 0)]),
  ([], [(7201263, 3221243545, 0)]),
  ([(1, .rows .cell (.rows .cell (.rows .cell (.rows (.rows .cell .cell) .cell))))], []),
  ([(1, .rows .cell .cell)], [])]

theorem run19_14Sweep : Plane.slim ⟨100, 105, 190, 106, 6, 4, 245, byParts⟩ 6 0 33 6 6 6 65520 0 19 12 524288 15 16 [(7, 0), (8, 0), (9, 0), (10, 0),
  (11, 0), (12, 0)] [(0, 1)] run19_14Hard run19_14Cuts 104 112 = true := by decide +kernel

theorem run19_14Table : hardAll true 83 0 run19_14Hard = true := by decide +kernel

theorem run19_14Codes : codes true 83 0 run19_14Cuts = true := by decide +kernel

def run19_15Hard : List Nat := []

def run19_15Cuts : Marks := [([], [(7345086, 1086774053, 1), (7397121, 1106035806, 14)]),
  ([], []),
  ([], [(7480703, 3221112590, 0)]),
  ([], [(7539906, 1101736448, 13), (7567294, 1086803465, 1), (7590623, 3221054685, 0)]),
  ([], []),
  ([], [(7696510, 1086820379, 1), (7696533, 1098823724, 10)]),
  ([], [(7761581, 1091696725, 2)]),
  ([], [(7821183, 3220934513, 0)])]

theorem run19_15Sweep : Plane.slim ⟨100, 105, 190, 106, 6, 4, 245, byParts⟩ 6 0 33 6 6 6 65520 0 19 12 524288 1 16 [(12, 0)] [(0, 15)] run19_15Hard
  run19_15Cuts 112 120 = true := by decide +kernel

theorem run19_15Table : hardAll true 83 0 run19_15Hard = true := by decide +kernel

theorem run19_15Codes : codes true 83 0 run19_15Cuts = true := by decide +kernel

def run19_16Hard : List Nat := []

def run19_16Cuts : Marks := [([], []),
  ([], [(7931438, 1086850788, 1), (7941877, 1098839597, 10)]),
  ([], [(7995471, 3220844801, 0), (8041199, 3220821421, 0), (8056293, 1098846917, 10)]),
  ([], [(8100398, 1086872388, 1), (8121983, 3220780275, 0)]),
  ([], []),
  ([], [(8205615, 3220737892, 0), (8223549, 1091726298, 2), (8248623, 3220716179, 0)]),
  ([], [(8271130, 1095294912, 5)]),
  ([], [(8342591, 3220668932, 0)])]

theorem run19_16Sweep : Plane.slim ⟨100, 105, 190, 106, 6, 4, 245, byParts⟩ 6 0 33 6 6 6 65520 0 19 12 524288 1 16 [(12, 0)] [(0, 15)] run19_16Hard
  run19_16Cuts 120 128 = true := by decide +kernel

theorem run19_16Table : hardAll true 83 0 run19_16Hard = true := by decide +kernel

theorem run19_16Codes : codes true 83 0 run19_16Cuts = true := by decide +kernel

def run20_0Hard : List Nat := []

def run20_0Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(482751, 1087026069, 0)])]

theorem run20_0Sweep : Plane.slim ⟨100, 105, 190, 106, 6, 3, 245, byParts⟩ 6 0 33 2 6 6 65528 0 20 13 1048576 1 8 [(13, 0)] [(0, 7)] run20_0Hard
  run20_0Cuts 0 8 = true := by decide +kernel

theorem run20_0Table : hardAll true 84 0 run20_0Hard = true := by decide +kernel

theorem run20_0Codes : codes true 84 0 run20_0Cuts = true := by decide +kernel

def run20_1Hard : List Nat := []

def run20_1Cuts : Marks := [([], [(575020, 1096736303, 3), (575966, 1093442215, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run20_1Sweep : Plane.slim ⟨100, 105, 190, 106, 6, 3, 245, byParts⟩ 6 0 33 2 6 6 65528 0 20 13 1048576 1 8 [(13, 0)] [(0, 7)] run20_1Hard
  run20_1Cuts 8 16 = true := by decide +kernel

theorem run20_1Table : hardAll true 84 0 run20_1Hard = true := by decide +kernel

theorem run20_1Codes : codes true 84 0 run20_1Cuts = true := by decide +kernel

def run20_2Hard : List Nat := []

def run20_2Cuts : Marks := [([], []),
  ([], [(1136367, 1087175154, 0)]),
  ([], [(1203473, 1101833953, 6)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1486572, 1096837858, 3)]),
  ([], [])]

theorem run20_2Sweep : Plane.slim ⟨100, 105, 190, 106, 6, 3, 245, byParts⟩ 6 0 33 2 6 6 65528 0 20 13 1048576 1 8 [(13, 0)] [(0, 7)] run20_2Hard
  run20_2Cuts 16 24 = true := by decide +kernel

theorem run20_2Table : hardAll true 84 0 run20_2Hard = true := by decide +kernel

theorem run20_2Codes : codes true 84 0 run20_2Cuts = true := by decide +kernel

def run20_3Hard : List Nat := []

def run20_3Cuts : Marks := [([], [(1613614, 1093557063, 1)]),
  ([], [(1648522, 1099528381, 5)]),
  ([], [(1712615, 1087298339, 0), (1761695, 1087308505, 0)]),
  ([], [(1832343, 1087323051, 0)]),
  ([], [(1844921, 1101867890, 6)]),
  ([], []),
  ([], []),
  ([], [])]

theorem run20_3Sweep : Plane.slim ⟨100, 105, 190, 106, 6, 3, 245, byParts⟩ 6 0 33 2 6 6 65528 0 20 13 1048576 1 8 [(13, 0)] [(0, 7)] run20_3Hard
  run20_3Cuts 24 32 = true := by decide +kernel

theorem run20_3Table : hardAll true 84 0 run20_3Hard = true := by decide +kernel

theorem run20_3Codes : codes true 84 0 run20_3Cuts = true := by decide +kernel

def run20_4Hard : List Nat := []

def run20_4Cuts : Marks := [([], []),
  ([], []),
  ([], [(2257455, 1087408510, 0), (2277882, 1099560266, 5)]),
  ([], [(2358764, 1096926605, 3)]),
  ([], [(2408191, 1087437996, 0)]),
  ([], [(2476637, 1095573542, 2)]),
  ([], []),
  ([], [])]

theorem run20_4Sweep : Plane.slim ⟨100, 105, 190, 106, 6, 3, 245, byParts⟩ 6 0 33 2 6 6 65528 0 20 13 1048576 1 8 [(13, 0)] [(0, 7)] run20_4Hard
  run20_4Cuts 32 40 = true := by decide +kernel

theorem run20_4Table : hardAll true 84 0 run20_4Hard = true := by decide +kernel

theorem run20_4Codes : codes true 84 0 run20_4Cuts = true := by decide +kernel

def run20_5Hard : List Nat := []

def run20_5Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3069679, 1087562700, 0)]),
  ([], [])]

theorem run20_5Sweep : Plane.slim ⟨100, 105, 190, 106, 6, 3, 245, byParts⟩ 6 0 33 2 6 6 65528 0 20 13 1048576 1 8 [(13, 0)] [(0, 7)] run20_5Hard
  run20_5Cuts 40 48 = true := by decide +kernel

theorem run20_5Table : hardAll true 84 0 run20_5Hard = true := by decide +kernel

theorem run20_5Codes : codes true 84 0 run20_5Cuts = true := by decide +kernel

def run20_6Hard : List Nat := []

def run20_6Cuts : Marks := [([], []),
  ([], []),
  ([], [(3309065, 1101937998, 6)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run20_6Sweep : Plane.slim ⟨100, 105, 190, 106, 6, 3, 245, byParts⟩ 6 0 33 2 6 6 65528 0 20 13 1048576 1 8 [(13, 0)] [(0, 7)] run20_6Hard
  run20_6Cuts 48 56 = true := by decide +kernel

theorem run20_6Table : hardAll true 84 0 run20_6Hard = true := by decide +kernel

theorem run20_6Codes : codes true 84 0 run20_6Cuts = true := by decide +kernel

def run20_7Hard : List Nat := []

def run20_7Cuts : Marks := [([], []),
  ([], [(3769439, 1087687015, 0)]),
  ([], []),
  ([], [(3891564, 1097066406, 3)]),
  ([], [(3941930, 1099636273, 5), (3954246, 1093777547, 1)]),
  ([], []),
  ([], [(4063903, 1087737201, 0)]),
  ([], [])]

theorem run20_7Sweep : Plane.slim ⟨100, 105, 190, 106, 6, 3, 245, byParts⟩ 6 0 33 2 6 6 65528 0 20 13 1048576 1 8 [(13, 0)] [(0, 7)] run20_7Hard
  run20_7Cuts 56 64 = true := by decide +kernel

theorem run20_7Table : hardAll true 84 0 run20_7Hard = true := by decide +kernel

theorem run20_7Codes : codes true 84 0 run20_7Cuts = true := by decide +kernel

def run20_8Hard : List Nat := []

def run20_8Cuts : Marks := [([], []),
  ([], [(4279679, 1087773229, 0)]),
  ([], []),
  ([], []),
  ([], [(4510729, 1101989266, 6), (4517871, 1087812295, 0)]),
  ([], []),
  ([], [(4619991, 1087828823, 0)]),
  ([], [(4685403, 1098496592, 4)])]

theorem run20_8Sweep : Plane.slim ⟨100, 105, 190, 106, 6, 3, 245, byParts⟩ 6 0 33 2 6 6 65528 0 20 13 1048576 1 8 [(13, 0)] [(0, 7)] run20_8Hard
  run20_8Cuts 64 72 = true := by decide +kernel

theorem run20_8Table : hardAll true 84 0 run20_8Hard = true := by decide +kernel

theorem run20_8Codes : codes true 84 0 run20_8Cuts = true := by decide +kernel

def run20_9Hard : List Nat := []

def run20_9Cuts : Marks := [([], []),
  ([], []),
  ([(3, .rows .cell .cell)], [(4900758, 1093855023, 1)]),
  ([], [(4953823, 1087881961, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run20_9Sweep : Plane.slim ⟨100, 105, 190, 106, 6, 3, 245, byParts⟩ 6 0 33 2 6 6 65528 0 20 13 1048576 1 8 [(12, 0), (13, 0)] [(0, 7)]
  run20_9Hard run20_9Cuts 72 80 = true := by decide +kernel

theorem run20_9Table : hardAll true 84 0 run20_9Hard = true := by decide +kernel

theorem run20_9Codes : codes true 84 0 run20_9Cuts = true := by decide +kernel

def run20_10Hard : List Nat := []

def run20_10Cuts : Marks := [([], []),
  ([], [(5357357, 1095820141, 2)]),
  ([], [(5399871, 1087950924, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run20_10Sweep : Plane.slim ⟨100, 105, 190, 106, 6, 3, 245, byParts⟩ 6 0 33 2 6 6 65528 0 20 13 1048576 1 8 [(13, 0)] [(0, 7)] run20_10Hard
  run20_10Cuts 80 88 = true := by decide +kernel

theorem run20_10Table : hardAll true 84 0 run20_10Hard = true := by decide +kernel

theorem run20_10Codes : codes true 84 0 run20_10Cuts = true := by decide +kernel

def run20_11Hard : List Nat := []

def run20_11Cuts : Marks := [([], [(5831995, 1098584740, 4)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(6098269, 1095875189, 2)]),
  ([], [(6170140, 1097244880, 3), (6174292, 1097245179, 3)]),
  ([], [])]

theorem run20_11Sweep : Plane.slim ⟨100, 105, 190, 106, 6, 3, 245, byParts⟩ 6 0 33 2 6 6 65528 0 20 13 1048576 1 8 [(13, 0)] [(0, 7)] run20_11Hard
  run20_11Cuts 88 96 = true := by decide +kernel

theorem run20_11Table : hardAll true 84 0 run20_11Hard = true := by decide +kernel

theorem run20_11Codes : codes true 84 0 run20_11Cuts = true := by decide +kernel

def run20_12Hard : List Nat := []

def run20_12Cuts : Marks := [([], []),
  ([], [(6402303, 1088098101, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run20_12Sweep : Plane.slim ⟨100, 105, 190, 106, 6, 3, 245, byParts⟩ 6 0 33 2 6 6 65528 0 20 13 1048576 1 8 [(13, 0)] [(0, 7)] run20_12Hard
  run20_12Cuts 96 104 = true := by decide +kernel

theorem run20_12Table : hardAll true 84 0 run20_12Hard = true := by decide +kernel

theorem run20_12Codes : codes true 84 0 run20_12Cuts = true := by decide +kernel

def run20_13Hard : List Nat := []

def run20_13Cuts : Marks := [([], []),
  ([], []),
  ([], [(6949175, 1088174242, 0)]),
  ([], []),
  ([], []),
  ([], [(7167223, 1088203846, 0)]),
  ([], []),
  ([], [(7322674, 1099763308, 5)])]

theorem run20_13Sweep : Plane.slim ⟨100, 105, 190, 106, 6, 3, 245, byParts⟩ 6 0 33 2 6 6 65528 0 20 13 1048576 1 8 [(13, 0)] [(0, 7)] run20_13Hard
  run20_13Cuts 104 112 = true := by decide +kernel

theorem run20_13Table : hardAll true 84 0 run20_13Hard = true := by decide +kernel

theorem run20_13Codes : codes true 84 0 run20_13Cuts = true := by decide +kernel

def run20_14Hard : List Nat := []

def run20_14Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [(7600871, 1088261508, 0)]),
  ([], [(7656747, 1098711332, 4)]),
  ([], []),
  ([], []),
  ([], [])]

theorem run20_14Sweep : Plane.slim ⟨100, 105, 190, 106, 6, 3, 245, byParts⟩ 6 0 33 2 6 6 65528 0 20 13 1048576 1 8 [(13, 0)] [(0, 7)] run20_14Hard
  run20_14Cuts 112 120 = true := by decide +kernel

theorem run20_14Table : hardAll true 84 0 run20_14Hard = true := by decide +kernel

theorem run20_14Codes : codes true 84 0 run20_14Cuts = true := by decide +kernel

def run20_15Hard : List Nat := []

def run20_15Cuts : Marks := [([], [(7926811, 1098728834, 4)]),
  ([], []),
  ([], []),
  ([], [(8077263, 1088323078, 0)]),
  ([], [(8134167, 1088330313, 0)]),
  ([], []),
  ([], []),
  ([], [])]

theorem run20_15Sweep : Plane.slim ⟨100, 105, 190, 106, 6, 3, 245, byParts⟩ 6 0 33 2 6 6 65528 0 20 13 1048576 1 8 [(13, 0)] [(0, 7)] run20_15Hard
  run20_15Cuts 120 128 = true := by decide +kernel

theorem run20_15Table : hardAll true 84 0 run20_15Hard = true := by decide +kernel

theorem run20_15Codes : codes true 84 0 run20_15Cuts = true := by decide +kernel

def run21_0Hard : List Nat := []

def run21_0Cuts : Marks := [([], []),
  ([], [(204950, 1097418910, 1), (208278, 1097419316, 1), (226783, 1094127372, 0)]),
  ([], []),
  ([], [])]

theorem run21_0Sweep : Plane.slim ⟨100, 160, 200, 111, 6, 2, 300, byParts⟩ 6 0 33 6 9 6 131068 0 21 15 2097152 1 4 [(15, 0)] [(0, 3)] run21_0Hard
  run21_0Cuts 0 4 = true := by decide +kernel

theorem run21_0Table : hardAll true 85 0 run21_0Hard = true := by decide +kernel

theorem run21_0Codes : codes true 85 0 run21_0Cuts = true := by decide +kernel

def run21_1Hard : List Nat := []

def run21_1Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run21_1Sweep : Plane.slim ⟨100, 160, 200, 111, 6, 2, 300, byParts⟩ 6 0 33 6 9 6 131068 0 21 15 2097152 1 4 [(15, 0)] [(0, 3)] run21_1Hard
  run21_1Cuts 4 8 = true := by decide +kernel

theorem run21_1Table : hardAll true 85 0 run21_1Hard = true := by decide +kernel

theorem run21_1Codes : codes true 85 0 run21_1Cuts = true := by decide +kernel

def run21_2Hard : List Nat := []

def run21_2Cuts : Marks := [([], [(1087211, 1094227190, 0)]),
  ([], [(1230177, 1099869468, 2), (1236819, 1094243615, 0)]),
  ([], []),
  ([], [])]

theorem run21_2Sweep : Plane.slim ⟨100, 160, 200, 111, 6, 2, 300, byParts⟩ 6 0 33 6 9 6 131068 0 21 15 2097152 1 4 [(15, 0)] [(0, 3)] run21_2Hard
  run21_2Cuts 8 12 = true := by decide +kernel

theorem run21_2Table : hardAll true 85 0 run21_2Hard = true := by decide +kernel

theorem run21_2Codes : codes true 85 0 run21_2Cuts = true := by decide +kernel

def run21_3Hard : List Nat := []

def run21_3Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run21_3Sweep : Plane.slim ⟨100, 160, 200, 111, 6, 2, 300, byParts⟩ 6 0 33 6 9 6 131068 0 21 15 2097152 1 4 [(15, 0)] [(0, 3)] run21_3Hard
  run21_3Cuts 12 16 = true := by decide +kernel

theorem run21_3Table : hardAll true 85 0 run21_3Hard = true := by decide +kernel

theorem run21_3Codes : codes true 85 0 run21_3Cuts = true := by decide +kernel

def run21_4Hard : List Nat := []

def run21_4Cuts : Marks := [([], []),
  ([], []),
  ([], [(2398095, 1094363054, 0), (2448919, 1094367984, 0)]),
  ([], [])]

theorem run21_4Sweep : Plane.slim ⟨100, 160, 200, 111, 6, 2, 300, byParts⟩ 6 0 33 6 9 6 131068 0 21 15 2097152 1 4 [(15, 0)] [(0, 3)] run21_4Hard
  run21_4Cuts 16 20 = true := by decide +kernel

theorem run21_4Table : hardAll true 85 0 run21_4Hard = true := by decide +kernel

theorem run21_4Codes : codes true 85 0 run21_4Cuts = true := by decide +kernel

def run21_5Hard : List Nat := []

def run21_5Cuts : Marks := [([], []),
  ([], [(2793133, 1099948407, 2)]),
  ([], []),
  ([], [])]

theorem run21_5Sweep : Plane.slim ⟨100, 160, 200, 111, 6, 2, 300, byParts⟩ 6 0 33 6 9 6 131068 0 21 15 2097152 1 4 [(15, 0)] [(0, 3)] run21_5Hard
  run21_5Cuts 20 24 = true := by decide +kernel

theorem run21_5Table : hardAll true 85 0 run21_5Hard = true := by decide +kernel

theorem run21_5Codes : codes true 85 0 run21_5Cuts = true := by decide +kernel

def run21_6Hard : List Nat := []

def run21_6Cuts : Marks := [([], []),
  ([], []),
  ([], [(3509763, 1094465907, 0)]),
  ([], [])]

theorem run21_6Sweep : Plane.slim ⟨100, 160, 200, 111, 6, 2, 300, byParts⟩ 6 0 33 6 9 6 131068 0 21 15 2097152 1 4 [(15, 0)] [(0, 3)] run21_6Hard
  run21_6Cuts 24 28 = true := by decide +kernel

theorem run21_6Table : hardAll true 85 0 run21_6Hard = true := by decide +kernel

theorem run21_6Codes : codes true 85 0 run21_6Cuts = true := by decide +kernel

end AsIf.Digamma
