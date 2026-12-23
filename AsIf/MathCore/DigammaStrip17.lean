import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades far78, far79, far80, far81, far82, far83, far84, far85, far86. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def far78_6Hard : List Nat := []

def far78_6Cuts : Marks := [([], [(6351935, 1092896969, 28), (6532176, 1092909714, 17)]),
  ([], [])]

theorem far78_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 14 78 19 14 14 [(0, 14)] far78_6Hard far78_6Cuts 12 14 =
  true := by decide +kernel

theorem far78_6Table : hardAll false 78 0 far78_6Hard = true := by decide +kernel

theorem far78_6Codes : codes false 78 0 far78_6Cuts = true := by decide +kernel

def far78_7Hard : List Nat := []

def far78_7Cuts : Marks := [([], [(7441677, 1092971758, 25)]),
  ([], [(7912572, 1093002496, 29), (7922431, 1093003129, 28), (7943958, 1093004513, 27)])]

theorem far78_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 14 78 19 14 14 [(0, 14)] far78_7Hard far78_7Cuts 14 16 =
  true := by decide +kernel

theorem far78_7Table : hardAll false 78 0 far78_7Hard = true := by decide +kernel

theorem far78_7Codes : codes false 78 0 far78_7Cuts = true := by decide +kernel

def far79_0Hard : List Nat := []

def far79_0Cuts : Marks := [([], [(104727, 1093045689, 25), (462839, 1093088994, 3)]),
  ([], [(538550, 1093097925, 31), (553606, 1093099693, 30)])]

theorem far79_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 15 79 19 14 14 [(0, 14)] far79_0Hard far79_0Cuts 0 2 = true
  := by decide +kernel

theorem far79_0Table : hardAll false 79 0 far79_0Hard = true := by decide +kernel

theorem far79_0Codes : codes false 79 0 far79_0Cuts = true := by decide +kernel

def far79_1Hard : List Nat := []

def far79_1Cuts : Marks := [([], []),
  ([], [(1718135, 1093228060, 23), (1727122, 1093228993, 22), (1778332, 1093234287, 19)])]

theorem far79_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 15 79 19 14 14 [(0, 14)] far79_1Hard far79_1Cuts 2 4 = true
  := by decide +kernel

theorem far79_1Table : hardAll false 79 0 far79_1Hard = true := by decide +kernel

theorem far79_1Codes : codes false 79 0 far79_1Cuts = true := by decide +kernel

def far79_2Hard : List Nat := []

def far79_2Cuts : Marks := [([], []),
  ([], [(2640609, 1093319649, 30), (3081358, 1093360737, 3)])]

theorem far79_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 15 79 19 14 14 [(0, 14)] far79_2Hard far79_2Cuts 4 6 = true
  := by decide +kernel

theorem far79_2Table : hardAll false 79 0 far79_2Hard = true := by decide +kernel

theorem far79_2Codes : codes false 79 0 far79_2Cuts = true := by decide +kernel

def far79_3Hard : List Nat := []

def far79_3Cuts : Marks := [([], [(3312266, 1093381638, 21), (3462786, 1093395041, 12)]),
  ([], [(3671260, 1093413326, 31)])]

theorem far79_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 15 79 19 14 14 [(0, 14)] far79_3Hard far79_3Cuts 6 8 = true
  := by decide +kernel

theorem far79_3Table : hardAll false 79 0 far79_3Hard = true := by decide +kernel

theorem far79_3Codes : codes false 79 0 far79_3Cuts = true := by decide +kernel

def far79_4Hard : List Nat := []

def far79_4Cuts : Marks := [([], []),
  ([], [(5177156, 1093536708, 4)])]

theorem far79_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 15 79 19 14 14 [(0, 14)] far79_4Hard far79_4Cuts 8 10 = true
  := by decide +kernel

theorem far79_4Table : hardAll false 79 0 far79_4Hard = true := by decide +kernel

theorem far79_4Codes : codes false 79 0 far79_4Cuts = true := by decide +kernel

def far79_5Hard : List Nat := []

def far79_5Cuts : Marks := [([], [(5547985, 1093564988, 13), (5684495, 1093575209, 5)]),
  ([], [])]

theorem far79_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 15 79 19 14 14 [(0, 14)] far79_5Hard far79_5Cuts 10 12 =
  true := by decide +kernel

theorem far79_5Table : hardAll false 79 0 far79_5Hard = true := by decide +kernel

theorem far79_5Codes : codes false 79 0 far79_5Cuts = true := by decide +kernel

def far79_6Hard : List Nat := []

def far79_6Cuts : Marks := [([], []),
  ([], [(7267176, 1093686962, 4)])]

theorem far79_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 15 79 19 14 14 [(0, 14)] far79_6Hard far79_6Cuts 12 14 =
  true := by decide +kernel

theorem far79_6Table : hardAll false 79 0 far79_6Hard = true := by decide +kernel

theorem far79_6Codes : codes false 79 0 far79_6Cuts = true := by decide +kernel

def far79_7Hard : List Nat := []

def far79_7Cuts : Marks := [([], []),
  ([], [(8181665, 1093746490, 12)])]

theorem far79_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 15 79 19 14 14 [(0, 14)] far79_7Hard far79_7Cuts 14 16 =
  true := by decide +kernel

theorem far79_7Table : hardAll false 79 0 far79_7Hard = true := by decide +kernel

theorem far79_7Codes : codes false 79 0 far79_7Cuts = true := by decide +kernel

def far80_0Hard : List Nat := []

def far80_0Cuts : Marks := [([], []),
  ([], [(853708, 1093861130, 11)])]

theorem far80_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 16 80 19 14 14 [(0, 14)] far80_0Hard far80_0Cuts 0 2 = true
  := by decide +kernel

theorem far80_0Table : hardAll false 80 0 far80_0Hard = true := by decide +kernel

theorem far80_0Codes : codes false 80 0 far80_0Cuts = true := by decide +kernel

def far80_1Hard : List Nat := []

def far80_1Cuts : Marks := [([], []),
  ([], [])]

theorem far80_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 16 80 19 14 14 [(0, 14)] far80_1Hard far80_1Cuts 2 4 = true
  := by decide +kernel

theorem far80_1Table : hardAll false 80 0 far80_1Hard = true := by decide +kernel

theorem far80_1Codes : codes false 80 0 far80_1Cuts = true := by decide +kernel

def far80_2Hard : List Nat := []

def far80_2Cuts : Marks := [([], [(2133434, 1093997110, 29), (2320659, 1094015605, 18)]),
  ([], [])]

theorem far80_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 16 80 19 14 14 [(0, 14)] far80_2Hard far80_2Cuts 4 6 = true
  := by decide +kernel

theorem far80_2Table : hardAll false 80 0 far80_2Hard = true := by decide +kernel

theorem far80_2Codes : codes false 80 0 far80_2Cuts = true := by decide +kernel

def far80_3Hard : List Nat := []

def far80_3Cuts : Marks := [([], [(3285847, 1094106091, 23), (3321540, 1094109292, 21)]),
  ([], [(4063777, 1094173734, 7), (4128237, 1094179148, 4)])]

theorem far80_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 16 80 19 14 14 [(0, 14)] far80_3Hard far80_3Cuts 6 8 = true
  := by decide +kernel

theorem far80_3Table : hardAll false 80 0 far80_3Hard = true := by decide +kernel

theorem far80_3Codes : codes false 80 0 far80_3Cuts = true := by decide +kernel

def far80_4Hard : List Nat := []

def far80_4Cuts : Marks := [([], [(4448658, 1094205652, 16)]),
  ([], [(4993097, 1094249206, 15), (5126054, 1094259573, 7)])]

theorem far80_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 16 80 19 14 14 [(0, 14)] far80_4Hard far80_4Cuts 8 10 = true
  := by decide +kernel

theorem far80_4Table : hardAll false 80 0 far80_4Hard = true := by decide +kernel

theorem far80_4Codes : codes false 80 0 far80_4Cuts = true := by decide +kernel

def far80_5Hard : List Nat := []

def far80_5Cuts : Marks := [([], [(5724597, 1094305014, 2)]),
  ([], [(6241581, 1094342738, 3)])]

theorem far80_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 16 80 19 14 14 [(0, 14)] far80_5Hard far80_5Cuts 10 12 =
  true := by decide +kernel

theorem far80_5Table : hardAll false 80 0 far80_5Hard = true := by decide +kernel

theorem far80_5Codes : codes false 80 0 far80_5Cuts = true := by decide +kernel

def far80_6Hard : List Nat := []

def far80_6Cuts : Marks := [([], [(6481683, 1094359808, 20)]),
  ([], [])]

theorem far80_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 16 80 19 14 14 [(0, 14)] far80_6Hard far80_6Cuts 12 14 =
  true := by decide +kernel

theorem far80_6Table : hardAll false 80 0 far80_6Hard = true := by decide +kernel

theorem far80_6Codes : codes false 80 0 far80_6Cuts = true := by decide +kernel

def far80_7Hard : List Nat := []

def far80_7Cuts : Marks := [([], []),
  ([], [(8055607, 1094465303, 20), (8136428, 1094470444, 15)])]

theorem far80_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 16 80 19 14 14 [(0, 14)] far80_7Hard far80_7Cuts 14 16 =
  true := by decide +kernel

theorem far80_7Table : hardAll false 80 0 far80_7Hard = true := by decide +kernel

theorem far80_7Codes : codes false 80 0 far80_7Cuts = true := by decide +kernel

def far81_0Hard : List Nat := []

def far81_0Cuts : Marks := [([], []),
  ([], [(790944, 1094580807, 15)])]

theorem far81_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 17 81 19 14 14 [(0, 14)] far81_0Hard far81_0Cuts 0 2 = true
  := by decide +kernel

theorem far81_0Table : hardAll false 81 0 far81_0Hard = true := by decide +kernel

theorem far81_0Codes : codes false 81 0 far81_0Cuts = true := by decide +kernel

def far81_1Hard : List Nat := []

def far81_1Cuts : Marks := [([], [(1336025, 1094641293, 14)]),
  ([], [])]

theorem far81_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 17 81 19 14 14 [(0, 14)] far81_1Hard far81_1Cuts 2 4 = true
  := by decide +kernel

theorem far81_1Table : hardAll false 81 0 far81_1Hard = true := by decide +kernel

theorem far81_1Codes : codes false 81 0 far81_1Cuts = true := by decide +kernel

def far81_2Hard : List Nat := []

def far81_2Cuts : Marks := [([(1, .cols .cell .cell)], [(2232713, 1094733779, 23), (2285577, 1094738985, 20)]),
  ([], [])]

theorem far81_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 17 81 19 14 14 [(0, 13), (0, 14)] far81_2Hard far81_2Cuts 4
  6 = true := by decide +kernel

theorem far81_2Table : hardAll false 81 0 far81_2Hard = true := by decide +kernel

theorem far81_2Codes : codes false 81 0 far81_2Cuts = true := by decide +kernel

def far81_3Hard : List Nat := []

def far81_3Cuts : Marks := [([], [(3502847, 1094852223, 10)]),
  ([], [(3902760, 1094886906, 17), (3967836, 1094892443, 13)])]

theorem far81_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 17 81 19 14 14 [(0, 14)] far81_3Hard far81_3Cuts 6 8 = true
  := by decide +kernel

theorem far81_3Table : hardAll false 81 0 far81_3Hard = true := by decide +kernel

theorem far81_3Codes : codes false 81 0 far81_3Cuts = true := by decide +kernel

def far81_4Hard : List Nat := []

def far81_4Cuts : Marks := [([], []),
  ([], [(5201339, 1094992218, 2)])]

theorem far81_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 17 81 19 14 14 [(0, 14)] far81_4Hard far81_4Cuts 8 10 = true
  := by decide +kernel

theorem far81_4Table : hardAll false 81 0 far81_4Hard = true := by decide +kernel

theorem far81_4Codes : codes false 81 0 far81_4Cuts = true := by decide +kernel

def far81_5Hard : List Nat := []

def far81_5Cuts : Marks := [([], [(5295849, 1094999486, 28)]),
  ([], [(5957106, 1095048968, 20), (6215739, 1095067705, 4)])]

theorem far81_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 17 81 19 14 14 [(0, 14)] far81_5Hard far81_5Cuts 10 12 =
  true := by decide +kernel

theorem far81_5Table : hardAll false 81 0 far81_5Hard = true := by decide +kernel

theorem far81_5Codes : codes false 81 0 far81_5Cuts = true := by decide +kernel

def far81_6Hard : List Nat := []

def far81_6Cuts : Marks := [([], []),
  ([], [])]

theorem far81_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 17 81 19 14 14 [(0, 14)] far81_6Hard far81_6Cuts 12 14 =
  true := by decide +kernel

theorem far81_6Table : hardAll false 81 0 far81_6Hard = true := by decide +kernel

theorem far81_6Codes : codes false 81 0 far81_6Cuts = true := by decide +kernel

def far81_7Hard : List Nat := []

def far81_7Cuts : Marks := [([], [(7725748, 1095170876, 8), (7801489, 1095175793, 3)]),
  ([], [(7877586, 1095180710, 31), (8096895, 1095194752, 17), (8206635, 1095201710, 11), (8231406, 1095203273, 9)])]

theorem far81_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 17 81 19 14 14 [(0, 14)] far81_7Hard far81_7Cuts 14 16 =
  true := by decide +kernel

theorem far81_7Table : hardAll false 81 0 far81_7Hard = true := by decide +kernel

theorem far81_7Codes : codes false 81 0 far81_7Cuts = true := by decide +kernel

def far82_0Hard : List Nat := []

def far82_0Cuts : Marks := [([], []),
  ([], [(925686, 1095322906, 7)])]

theorem far82_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 18 82 19 14 14 [(0, 14)] far82_0Hard far82_0Cuts 0 2 = true
  := by decide +kernel

theorem far82_0Table : hardAll false 82 0 far82_0Hard = true := by decide +kernel

theorem far82_0Codes : codes false 82 0 far82_0Cuts = true := by decide +kernel

def far82_1Hard : List Nat := []

def far82_1Cuts : Marks := [([], [(1255396, 1095359382, 19), (1299108, 1095364123, 16)]),
  ([], [(2001037, 1095437472, 5)])]

theorem far82_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 18 82 19 14 14 [(0, 14)] far82_1Hard far82_1Cuts 2 4 = true
  := by decide +kernel

theorem far82_1Table : hardAll false 82 0 far82_1Hard = true := by decide +kernel

theorem far82_1Codes : codes false 82 0 far82_1Cuts = true := by decide +kernel

def far82_2Hard : List Nat := []

def far82_2Cuts : Marks := [([], [(2381223, 1095475157, 14)]),
  ([], [(3123519, 1095545048, 1)])]

theorem far82_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 18 82 19 14 14 [(0, 14)] far82_2Hard far82_2Cuts 4 6 = true
  := by decide +kernel

theorem far82_2Table : hardAll false 82 0 far82_2Hard = true := by decide +kernel

theorem far82_2Codes : codes false 82 0 far82_2Cuts = true := by decide +kernel

def far82_3Hard : List Nat := []

def far82_3Cuts : Marks := [([], [(3474191, 1095576512, 11), (3595268, 1095587160, 4)]),
  ([], [(3799796, 1095604905, 24), (3916437, 1095614892, 16), (3969794, 1095619428, 13), (4185150, 1095637543, 0)])]

theorem far82_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 18 82 19 14 14 [(0, 14)] far82_3Hard far82_3Cuts 6 8 = true
  := by decide +kernel

theorem far82_3Table : hardAll false 82 0 far82_3Hard = true := by decide +kernel

theorem far82_3Codes : codes false 82 0 far82_3Cuts = true := by decide +kernel

def far82_4Hard : List Nat := []

def far82_4Cuts : Marks := [([], [(4209660, 1095639586, 31), (4222426, 1095640647, 30), (4450569, 1095659448, 16)]),
  ([], [(4801992, 1095687762, 26)])]

theorem far82_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 18 82 19 14 14 [(0, 14)] far82_4Hard far82_4Cuts 8 10 = true
  := by decide +kernel

theorem far82_4Table : hardAll false 82 0 far82_4Hard = true := by decide +kernel

theorem far82_4Codes : codes false 82 0 far82_4Cuts = true := by decide +kernel

def far82_5Hard : List Nat := []

def far82_5Cuts : Marks := [([], [(5415129, 1095735405, 21), (5672544, 1095754779, 5), (5735159, 1095759437, 1), (5750981, 1095760612, 0)]),
  ([], [(6137319, 1095788878, 9)])]

theorem far82_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 18 82 19 14 14 [(0, 14)] far82_5Hard far82_5Cuts 10 12 =
  true := by decide +kernel

theorem far82_5Table : hardAll false 82 0 far82_5Hard = true := by decide +kernel

theorem far82_5Codes : codes false 82 0 far82_5Cuts = true := by decide +kernel

def far82_6Hard : List Nat := []

def far82_6Cuts : Marks := [([], [(6659604, 1095825918, 9)]),
  ([], [(6871090, 1095840551, 28)])]

theorem far82_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 18 82 19 14 14 [(0, 14)] far82_6Hard far82_6Cuts 12 14 =
  true := by decide +kernel

theorem far82_6Table : hardAll false 82 0 far82_6Hard = true := by decide +kernel

theorem far82_6Codes : codes false 82 0 far82_6Cuts = true := by decide +kernel

def far82_7Hard : List Nat := []

def far82_7Cuts : Marks := [([], [(7479920, 1095881574, 23)]),
  ([], [(8173709, 1095926446, 13), (8224061, 1095929629, 10), (8361846, 1095938290, 1)])]

theorem far82_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 18 82 19 14 14 [(0, 14)] far82_7Hard far82_7Cuts 14 16 =
  true := by decide +kernel

theorem far82_7Table : hardAll false 82 0 far82_7Hard = true := by decide +kernel

theorem far82_7Codes : codes false 82 0 far82_7Cuts = true := by decide +kernel

def far83_0Hard : List Nat := []

def far83_0Cuts : Marks := [([], []),
  ([], [(961763, 1096053778, 5), (1030247, 1096061430, 1)])]

theorem far83_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 19 83 19 14 14 [(0, 14)] far83_0Hard far83_0Cuts 0 2 = true
  := by decide +kernel

theorem far83_0Table : hardAll false 83 0 far83_0Hard = true := by decide +kernel

theorem far83_0Codes : codes false 83 0 far83_0Cuts = true := by decide +kernel

def far83_1Hard : List Nat := []

def far83_1Cuts : Marks := [([], [(1414796, 1096103389, 9), (1420192, 1096103966, 9)]),
  ([], [(1809432, 1096144773, 17), (2086576, 1096172888, 0)])]

theorem far83_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 19 83 19 14 14 [(0, 14)] far83_1Hard far83_1Cuts 2 4 = true
  := by decide +kernel

theorem far83_1Table : hardAll false 83 0 far83_1Hard = true := by decide +kernel

theorem far83_1Codes : codes false 83 0 far83_1Cuts = true := by decide +kernel

def far83_2Hard : List Nat := []

def far83_2Cuts : Marks := [([], [(2592599, 1096222357, 1)]),
  ([], [(2625805, 1096225522, 31), (2665867, 1096229329, 29)])]

theorem far83_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 19 83 19 14 14 [(0, 14)] far83_2Hard far83_2Cuts 4 6 = true
  := by decide +kernel

theorem far83_2Table : hardAll false 83 0 far83_2Hard = true := by decide +kernel

theorem far83_2Codes : codes false 83 0 far83_2Cuts = true := by decide +kernel

def far83_3Hard : List Nat := []

def far83_3Cuts : Marks := [([], [(3283559, 1096286343, 23), (3440760, 1096300370, 13), (3664092, 1096319983, 0)]),
  ([], [(3805328, 1096332199, 23)])]

theorem far83_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 19 83 19 14 14 [(0, 14)] far83_3Hard far83_3Cuts 6 8 = true
  := by decide +kernel

theorem far83_3Table : hardAll false 83 0 far83_3Hard = true := by decide +kernel

theorem far83_3Codes : codes false 83 0 far83_3Cuts = true := by decide +kernel

def far83_4Hard : List Nat := []

def far83_4Cuts : Marks := [([], [(4303419, 1096374178, 25)]),
  ([], [])]

theorem far83_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 19 83 19 14 14 [(0, 14)] far83_4Hard far83_4Cuts 8 10 = true
  := by decide +kernel

theorem far83_4Table : hardAll false 83 0 far83_4Hard = true := by decide +kernel

theorem far83_4Codes : codes false 83 0 far83_4Cuts = true := by decide +kernel

def far83_5Hard : List Nat := []

def far83_5Cuts : Marks := [([], []),
  ([], [(5767481, 1096488652, 31), (5770951, 1096488910, 31)])]

theorem far83_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 19 83 19 14 14 [(0, 14)] far83_5Hard far83_5Cuts 10 12 =
  true := by decide +kernel

theorem far83_5Table : hardAll false 83 0 far83_5Hard = true := by decide +kernel

theorem far83_5Codes : codes false 83 0 far83_5Cuts = true := by decide +kernel

def far83_6Hard : List Nat := []

def far83_6Cuts : Marks := [([], []),
  ([], [])]

theorem far83_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 19 83 19 14 14 [(0, 14)] far83_6Hard far83_6Cuts 12 14 =
  true := by decide +kernel

theorem far83_6Table : hardAll false 83 0 far83_6Hard = true := by decide +kernel

theorem far83_6Codes : codes false 83 0 far83_6Cuts = true := by decide +kernel

def far83_7Hard : List Nat := []

def far83_7Cuts : Marks := [([], []),
  ([], [(8009705, 1096642829, 23), (8248858, 1096658010, 8)])]

theorem far83_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 19 83 19 14 14 [(0, 14)] far83_7Hard far83_7Cuts 14 16 =
  true := by decide +kernel

theorem far83_7Table : hardAll false 83 0 far83_7Hard = true := by decide +kernel

theorem far83_7Codes : codes false 83 0 far83_7Cuts = true := by decide +kernel

def far84_0Hard : List Nat := []

def far84_0Cuts : Marks := [([], [(261390, 1096698957, 16)]),
  ([], [(575028, 1096736303, 28), (708061, 1096751751, 20)])]

theorem far84_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 20 84 19 14 14 [(0, 14)] far84_0Hard far84_0Cuts 0 2 = true
  := by decide +kernel

theorem far84_0Table : hardAll false 84 0 far84_0Hard = true := by decide +kernel

theorem far84_0Codes : codes false 84 0 far84_0Cuts = true := by decide +kernel

def far84_1Hard : List Nat := []

def far84_1Cuts : Marks := [([], [(1146383, 1096801098, 26), (1341011, 1096822286, 14), (1486580, 1096837858, 5)]),
  ([], [])]

theorem far84_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 20 84 19 14 14 [(0, 14)] far84_1Hard far84_1Cuts 2 4 = true
  := by decide +kernel

theorem far84_1Table : hardAll false 84 0 far84_1Hard = true := by decide +kernel

theorem far84_1Codes : codes false 84 0 far84_1Cuts = true := by decide +kernel

def far84_2Hard : List Nat := []

def far84_2Cuts : Marks := [([], [(2149723, 1096906009, 28), (2342109, 1096924978, 17), (2352327, 1096925977, 16)]),
  ([], [(2669042, 1096956449, 29), (2821291, 1096970787, 19)])]

theorem far84_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 20 84 19 14 14 [(0, 14)] far84_2Hard far84_2Cuts 4 6 = true
  := by decide +kernel

theorem far84_2Table : hardAll false 84 0 far84_2Hard = true := by decide +kernel

theorem far84_2Codes : codes false 84 0 far84_2Cuts = true := by decide +kernel

def far84_3Hard : List Nat := []

def far84_3Cuts : Marks := [([], [(3172665, 1097003151, 30), (3262630, 1097011278, 24), (3329043, 1097017238, 20)]),
  ([], [(3891572, 1097066406, 18)])]

theorem far84_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 20 84 19 14 14 [(0, 14)] far84_3Hard far84_3Cuts 6 8 = true
  := by decide +kernel

theorem far84_3Table : hardAll false 84 0 far84_3Hard = true := by decide +kernel

theorem far84_3Codes : codes false 84 0 far84_3Cuts = true := by decide +kernel

def far84_4Hard : List Nat := []

def far84_4Cuts : Marks := [([], [(4455272, 1097113467, 16)]),
  ([], [(4864497, 1097146355, 23)])]

theorem far84_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 20 84 19 14 14 [(0, 14)] far84_4Hard far84_4Cuts 8 10 = true
  := by decide +kernel

theorem far84_4Table : hardAll false 84 0 far84_4Hard = true := by decide +kernel

theorem far84_4Codes : codes false 84 0 far84_4Cuts = true := by decide +kernel

def far84_5Hard : List Nat := []

def far84_5Cuts : Marks := [([], [(5253258, 1097176671, 31)]),
  ([], [(6174300, 1097245179, 7), (6177578, 1097245415, 6)])]

theorem far84_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 20 84 19 14 14 [(0, 14)] far84_5Hard far84_5Cuts 10 12 =
  true := by decide +kernel

theorem far84_5Table : hardAll false 84 0 far84_5Hard = true := by decide +kernel

theorem far84_5Codes : codes false 84 0 far84_5Cuts = true := by decide +kernel

def far84_6Hard : List Nat := []

def far84_6Cuts : Marks := [([], [(6339374, 1097256998, 29)]),
  ([], [])]

theorem far84_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 20 84 19 14 14 [(0, 14)] far84_6Hard far84_6Cuts 12 14 =
  true := by decide +kernel

theorem far84_6Table : hardAll false 84 0 far84_6Hard = true := by decide +kernel

theorem far84_6Codes : codes false 84 0 far84_6Cuts = true := by decide +kernel

def far84_7Hard : List Nat := []

def far84_7Cuts : Marks := [([], []),
  ([], [])]

theorem far84_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 20 84 19 14 14 [(0, 14)] far84_7Hard far84_7Cuts 14 16 =
  true := by decide +kernel

theorem far84_7Table : hardAll false 84 0 far84_7Hard = true := by decide +kernel

theorem far84_7Codes : codes false 84 0 far84_7Cuts = true := by decide +kernel

def far85_0Hard : List Nat := []

def far85_0Cuts : Marks := [([], [(106205, 1097406792, 25), (208282, 1097419316, 19), (292432, 1097429531, 14)]),
  ([], [])]

theorem far85_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 21 85 19 14 14 [(0, 14)] far85_0Hard far85_0Cuts 0 2 = true
  := by decide +kernel

theorem far85_0Table : hardAll false 85 0 far85_0Hard = true := by decide +kernel

theorem far85_0Codes : codes false 85 0 far85_0Cuts = true := by decide +kernel

def far85_1Hard : List Nat := []

def far85_1Cuts : Marks := [([], [(1458539, 1097561694, 6)]),
  ([(18, .cols .cell .cell)], [(1745400, 1097591803, 21), (1872144, 1097604836, 13)])]

theorem far85_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 21 85 19 14 14 [(0, 13), (0, 14)] far85_1Hard far85_1Cuts 2
  4 = true := by decide +kernel

theorem far85_1Table : hardAll false 85 0 far85_1Hard = true := by decide +kernel

theorem far85_1Codes : codes false 85 0 far85_1Cuts = true := by decide +kernel

def far85_2Hard : List Nat := []

def far85_2Cuts : Marks := [([], [(2158423, 1097633692, 28), (2311496, 1097648800, 18), (2401045, 1097657539, 13)]),
  ([], [(2956473, 1097710174, 11)])]

theorem far85_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 21 85 19 14 14 [(0, 14)] far85_2Hard far85_2Cuts 4 6 = true
  := by decide +kernel

theorem far85_2Table : hardAll false 85 0 far85_2Hard = true := by decide +kernel

theorem far85_2Codes : codes false 85 0 far85_2Cuts = true := by decide +kernel

def far85_3Hard : List Nat := []

def far85_3Cuts : Marks := [([], [(3181669, 1097730784, 29)]),
  ([], [])]

theorem far85_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 21 85 19 14 14 [(0, 14)] far85_3Hard far85_3Cuts 6 8 = true
  := by decide +kernel

theorem far85_3Table : hardAll false 85 0 far85_3Hard = true := by decide +kernel

theorem far85_3Codes : codes false 85 0 far85_3Cuts = true := by decide +kernel

def far85_4Hard : List Nat := []

def far85_4Cuts : Marks := [([], [(4207838, 1097819887, 31)]),
  ([], [])]

theorem far85_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 21 85 19 14 14 [(0, 14)] far85_4Hard far85_4Cuts 8 10 = true
  := by decide +kernel

theorem far85_4Table : hardAll false 85 0 far85_4Hard = true := by decide +kernel

theorem far85_4Codes : codes false 85 0 far85_4Cuts = true := by decide +kernel

def far85_5Hard : List Nat := []

def far85_5Cuts : Marks := [([], [(5669292, 1097934990, 5)]),
  ([], [(5816986, 1097945948, 28), (5924825, 1097953878, 22), (6128075, 1097968663, 9)])]

theorem far85_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 21 85 19 14 14 [(0, 14)] far85_5Hard far85_5Cuts 10 12 =
  true := by decide +kernel

theorem far85_5Table : hardAll false 85 0 far85_5Hard = true := by decide +kernel

theorem far85_5Codes : codes false 85 0 far85_5Cuts = true := by decide +kernel

def far85_6Hard : List Nat := []

def far85_6Cuts : Marks := [([], []),
  ([], [])]

theorem far85_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 21 85 19 14 14 [(0, 14)] far85_6Hard far85_6Cuts 12 14 =
  true := by decide +kernel

theorem far85_6Table : hardAll false 85 0 far85_6Hard = true := by decide +kernel

theorem far85_6Codes : codes false 85 0 far85_6Cuts = true := by decide +kernel

def far85_7Hard : List Nat := []

def far85_7Cuts : Marks := [([(1, .cols .cell .cell)], []),
  ([], [(7898201, 1098089310, 29), (8047024, 1098098847, 20), (8059427, 1098099639, 20), (8230441, 1098110485, 9)])]

theorem far85_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 21 85 19 14 14 [(0, 13), (0, 14)] far85_7Hard far85_7Cuts 14
  16 = true := by decide +kernel

theorem far85_7Table : hardAll false 85 0 far85_7Hard = true := by decide +kernel

theorem far85_7Codes : codes false 85 0 far85_7Cuts = true := by decide +kernel

def far86_0Hard : List Nat := []

def far86_0Cuts : Marks := [([], [(209474, 1098146280, 19), (262212, 1098152692, 15)]),
  ([(30, .cols .cell .cell)], [(890243, 1098226179, 9)])]

theorem far86_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 22 86 19 14 14 [(0, 13), (0, 14)] far86_0Hard far86_0Cuts 0
  2 = true := by decide +kernel

theorem far86_0Table : hardAll false 86 0 far86_0Hard = true := by decide +kernel

theorem far86_0Codes : codes false 86 0 far86_0Cuts = true := by decide +kernel

def far86_1Hard : List Nat := []

def far86_1Cuts : Marks := [([], [(1067668, 1098246041, 30), (1328295, 1098274549, 14)]),
  ([], [])]

theorem far86_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 22 86 19 14 14 [(0, 14)] far86_1Hard far86_1Cuts 2 4 = true
  := by decide +kernel

theorem far86_1Table : hardAll false 86 0 far86_1Hard = true := by decide +kernel

theorem far86_1Codes : codes false 86 0 far86_1Cuts = true := by decide +kernel

def far86_2Hard : List Nat := []

def far86_2Cuts : Marks := [([], [(2099599, 1098354645, 31), (2436432, 1098387790, 11)]),
  ([], [(2690879, 1098412153, 27), (2875728, 1098429503, 16), (3092038, 1098449448, 3)])]

theorem far86_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 22 86 19 14 14 [(0, 14)] far86_2Hard far86_2Cuts 4 6 = true
  := by decide +kernel

theorem far86_2Table : hardAll false 86 0 far86_2Hard = true := by decide +kernel

theorem far86_2Codes : codes false 86 0 far86_2Cuts = true := by decide +kernel

def far86_3Hard : List Nat := []

def far86_3Cuts : Marks := [([], [(3159615, 1098455601, 31), (3173489, 1098456860, 30), (3508119, 1098486778, 9)]),
  ([], [(3798735, 1098512084, 24), (4145925, 1098541538, 2)])]

theorem far86_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 22 86 19 14 14 [(0, 14)] far86_3Hard far86_3Cuts 6 8 = true
  := by decide +kernel

theorem far86_3Table : hardAll false 86 0 far86_3Hard = true := by decide +kernel

theorem far86_3Codes : codes false 86 0 far86_3Cuts = true := by decide +kernel

end AsIf.Digamma
