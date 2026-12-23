import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run21, run22. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run21_7Hard : List Nat := []

def run21_7Cuts : Marks := [([], [(3718629, 1099990100, 2), (3782763, 1094489693, 0)]),
  ([], []),
  ([], []),
  ([], [(4114181, 1100006955, 2), (4171785, 1100009365, 2)])]

theorem run21_7Sweep : Plane.slim ⟨100, 160, 200, 111, 6, 2, 300, byParts⟩ 6 0 33 6 9 6 131068 0 21 15 2097152 1 4 [(15, 0)] [(0, 3)] run21_7Hard
  run21_7Cuts 28 32 = true := by decide +kernel

theorem run21_7Table : hardAll true 85 0 run21_7Hard = true := by decide +kernel

theorem run21_7Codes : codes true 85 0 run21_7Cuts = true := by decide +kernel

def run21_8Hard : List Nat := []

def run21_8Cuts : Marks := [([], [(4207834, 1097819887, 1)]),
  ([], [(4445585, 1100020670, 2)]),
  ([], [(4520179, 1094551372, 0)]),
  ([], [])]

theorem run21_8Sweep : Plane.slim ⟨100, 160, 200, 111, 6, 2, 300, byParts⟩ 6 0 33 6 9 6 131068 0 21 15 2097152 1 4 [(15, 0)] [(0, 3)] run21_8Hard
  run21_8Cuts 32 36 = true := by decide +kernel

theorem run21_8Table : hardAll true 85 0 run21_8Hard = true := by decide +kernel

theorem run21_8Codes : codes true 85 0 run21_8Cuts = true := by decide +kernel

def run21_9Hard : List Nat := []

def run21_9Cuts : Marks := [([], []),
  ([], [(4863899, 1094578928, 0)]),
  ([], [(5033833, 1100044166, 2)]),
  ([], [])]

theorem run21_9Sweep : Plane.slim ⟨100, 160, 200, 111, 6, 2, 300, byParts⟩ 6 0 33 6 9 6 131068 0 21 15 2097152 1 4 [(15, 0)] [(0, 3)] run21_9Hard
  run21_9Cuts 36 40 = true := by decide +kernel

theorem run21_9Table : hardAll true 85 0 run21_9Hard = true := by decide +kernel

theorem run21_9Codes : codes true 85 0 run21_9Cuts = true := by decide +kernel

def run21_10Hard : List Nat := []

def run21_10Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [(5713743, 1094644102, 0)])]

theorem run21_10Sweep : Plane.slim ⟨100, 160, 200, 111, 6, 2, 300, byParts⟩ 6 0 33 6 9 6 131068 0 21 15 2097152 1 4 [(15, 0)] [(0, 3)] run21_10Hard
  run21_10Cuts 40 44 = true := by decide +kernel

theorem run21_10Table : hardAll true 85 0 run21_10Hard = true := by decide +kernel

theorem run21_10Codes : codes true 85 0 run21_10Cuts = true := by decide +kernel

def run21_11Hard : List Nat := []

def run21_11Cuts : Marks := [([], [(5816982, 1097945948, 1), (5868445, 1100075794, 2), (5892613, 1100076681, 2)]),
  ([], [(5906223, 1094658317, 0)]),
  ([], []),
  ([], [])]

theorem run21_11Sweep : Plane.slim ⟨100, 160, 200, 111, 6, 2, 300, byParts⟩ 6 0 33 6 9 6 131068 0 21 15 2097152 1 4 [(15, 0)] [(0, 3)] run21_11Hard
  run21_11Cuts 44 48 = true := by decide +kernel

theorem run21_11Table : hardAll true 85 0 run21_11Hard = true := by decide +kernel

theorem run21_11Codes : codes true 85 0 run21_11Cuts = true := by decide +kernel

def run21_12Hard : List Nat := []

def run21_12Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run21_12Sweep : Plane.slim ⟨100, 160, 200, 111, 6, 2, 300, byParts⟩ 6 0 33 6 9 6 131068 0 21 15 2097152 1 4 [(15, 0)] [(0, 3)] run21_12Hard
  run21_12Cuts 48 52 = true := by decide +kernel

theorem run21_12Table : hardAll true 85 0 run21_12Hard = true := by decide +kernel

theorem run21_12Codes : codes true 85 0 run21_12Cuts = true := by decide +kernel

def run21_13Hard : List Nat := []

def run21_13Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run21_13Sweep : Plane.slim ⟨100, 160, 200, 111, 6, 2, 300, byParts⟩ 6 0 33 6 9 6 131068 0 21 15 2097152 1 4 [(15, 0)] [(0, 3)] run21_13Hard
  run21_13Cuts 52 56 = true := by decide +kernel

theorem run21_13Table : hardAll true 85 0 run21_13Hard = true := by decide +kernel

theorem run21_13Codes : codes true 85 0 run21_13Cuts = true := by decide +kernel

def run21_14Hard : List Nat := []

def run21_14Cuts : Marks := [([], [(7419293, 1100129931, 2)]),
  ([], []),
  ([], []),
  ([], [(7779031, 1094787410, 0)])]

theorem run21_14Sweep : Plane.slim ⟨100, 160, 200, 111, 6, 2, 300, byParts⟩ 6 0 33 6 9 6 131068 0 21 15 2097152 1 4 [(15, 0)] [(0, 3)] run21_14Hard
  run21_14Cuts 56 60 = true := by decide +kernel

theorem run21_14Table : hardAll true 85 0 run21_14Hard = true := by decide +kernel

theorem run21_14Codes : codes true 85 0 run21_14Cuts = true := by decide +kernel

def run21_15Hard : List Nat := []

def run21_15Cuts : Marks := [([], [(7929675, 1094797136, 0)]),
  ([], [(8075331, 1094806454, 0)]),
  ([], []),
  ([], [])]

theorem run21_15Sweep : Plane.slim ⟨100, 160, 200, 111, 6, 2, 300, byParts⟩ 6 0 33 6 9 6 131068 0 21 15 2097152 1 4 [(15, 0)] [(0, 3)] run21_15Hard
  run21_15Cuts 60 64 = true := by decide +kernel

theorem run21_15Table : hardAll true 85 0 run21_15Hard = true := by decide +kernel

theorem run21_15Codes : codes true 85 0 run21_15Cuts = true := by decide +kernel

def run22_0Hard : List Nat := []

def run22_0Cuts : Marks := [([], []),
  ([], [(77043, 1098130004, 0), (114295, 1098134608, 0)]),
  ([], [(168685, 1098141293, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(460503, 1098176456, 0)]),
  ([], [(559487, 1098188120, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(890241, 1098226179, 0), (893259, 1098226520, 0)]),
  ([], [(958121, 1098233823, 0)]),
  ([], []),
  ([], [(1075831, 1098246946, 0)]),
  ([], [(1154611, 1098255637, 0)]),
  ([], []),
  ([], []),
  ([], [(1328293, 1098274549, 0)])]

theorem run22_0Sweep : Plane.slim ⟨100, 150, 158, 90, 5, 1, 290, byParts⟩ 5 0 33 5 9 5 65534 0 22 15 4194304 1 2 [(15, 0)] [(0, 1)] run22_0Hard
  run22_0Cuts 0 21 = true := by decide +kernel

theorem run22_0Table : hardAll true 86 0 run22_0Hard = true := by decide +kernel

theorem run22_0Codes : codes true 86 0 run22_0Cuts = true := by decide +kernel

def run22_1Hard : List Nat := []

def run22_1Cuts : Marks := [([], []),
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
  ([], [(2099597, 1098354645, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(2509051, 1098394802, 0)]),
  ([], []),
  ([], []),
  ([], [(2690877, 1098412153, 0)])]

theorem run22_1Sweep : Plane.slim ⟨100, 150, 158, 90, 5, 1, 290, byParts⟩ 5 0 33 5 9 5 65534 0 22 15 4194304 1 2 [(15, 0)] [(0, 1)] run22_1Hard
  run22_1Cuts 21 42 = true := by decide +kernel

theorem run22_1Table : hardAll true 86 0 run22_1Hard = true := by decide +kernel

theorem run22_1Codes : codes true 86 0 run22_1Cuts = true := by decide +kernel

def run22_2Hard : List Nat := []

def run22_2Cuts : Marks := [([], [(2790017, 1098421494, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3159613, 1098455601, 0), (3173487, 1098456860, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3508117, 1098486778, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3798733, 1098512084, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run22_2Sweep : Plane.slim ⟨100, 150, 158, 90, 5, 1, 290, byParts⟩ 5 0 33 5 9 5 65534 0 22 15 4194304 1 2 [(15, 0)] [(0, 1)] run22_2Hard
  run22_2Cuts 42 63 = true := by decide +kernel

theorem run22_2Table : hardAll true 86 0 run22_2Hard = true := by decide +kernel

theorem run22_2Codes : codes true 86 0 run22_2Cuts = true := by decide +kernel

def run22_3Hard : List Nat := []

def run22_3Cuts : Marks := [([], [(4145923, 1098541538, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(4759437, 1098591646, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(5137955, 1098621406, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run22_3Sweep : Plane.slim ⟨100, 150, 158, 90, 5, 1, 290, byParts⟩ 5 0 33 5 9 5 65534 0 22 15 4194304 1 2 [(15, 0)] [(0, 1)] run22_3Hard
  run22_3Cuts 63 84 = true := by decide +kernel

theorem run22_3Table : hardAll true 86 0 run22_3Hard = true := by decide +kernel

theorem run22_3Codes : codes true 86 0 run22_3Cuts = true := by decide +kernel

def run22_4Hard : List Nat := []

def run22_4Cuts : Marks := [([], []),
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
  ([], [(6274355, 1098705995, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(6572157, 1098727077, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run22_4Sweep : Plane.slim ⟨100, 150, 158, 90, 5, 1, 290, byParts⟩ 5 0 33 5 9 5 65534 0 22 15 4194304 1 2 [(15, 0)] [(0, 1)] run22_4Hard
  run22_4Cuts 84 105 = true := by decide +kernel

theorem run22_4Table : hardAll true 86 0 run22_4Hard = true := by decide +kernel

theorem run22_4Codes : codes true 86 0 run22_4Cuts = true := by decide +kernel

def run22_5Hard : List Nat := []

def run22_5Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7313063, 1098777762, 0)]),
  ([], []),
  ([], []),
  ([], [(7513641, 1098791071, 0)]),
  ([], []),
  ([], [(7664139, 1098800949, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(8032333, 1098824727, 0)]),
  ([], []),
  ([], []),
  ([], [])]

theorem run22_5Sweep : Plane.slim ⟨100, 150, 158, 90, 5, 1, 290, byParts⟩ 5 0 33 5 9 5 65534 0 22 15 4194304 1 2 [(15, 0)] [(0, 1)] run22_5Hard
  run22_5Cuts 105 126 = true := by decide +kernel

theorem run22_5Table : hardAll true 86 0 run22_5Hard = true := by decide +kernel

theorem run22_5Codes : codes true 86 0 run22_5Cuts = true := by decide +kernel

def run22_6Hard : List Nat := []

def run22_6Cuts : Marks := [([], []),
  ([], [])]

theorem run22_6Sweep : Plane.slim ⟨100, 150, 158, 90, 5, 1, 290, byParts⟩ 5 0 33 5 9 5 65534 0 22 15 4194304 1 2 [(15, 0)] [(0, 1)] run22_6Hard
  run22_6Cuts 126 128 = true := by decide +kernel

theorem run22_6Table : hardAll true 86 0 run22_6Hard = true := by decide +kernel

theorem run22_6Codes : codes true 86 0 run22_6Cuts = true := by decide +kernel

end AsIf.Digamma
