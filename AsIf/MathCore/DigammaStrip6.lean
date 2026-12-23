import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades low56, low57, low58, low59, low60, low61, low62, low63, left19. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def low56_6Hard : List Nat := []

def low56_6Cuts : Marks := [([], []),
  ([], [])]

theorem low56_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 362, byValue 12⟩ .low 14 5 9 3 56 19 14 14 [(0, 14)] low56_6Hard low56_6Cuts 12 14 = true
  := by decide +kernel

theorem low56_6Table : hardAll false 56 0 low56_6Hard = true := by decide +kernel

theorem low56_6Codes : codes false 56 0 low56_6Cuts = true := by decide +kernel

def low56_7Hard : List Nat := []

def low56_7Cuts : Marks := [([], []),
  ([], [])]

theorem low56_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 362, byValue 12⟩ .low 14 5 9 3 56 19 14 14 [(0, 14)] low56_7Hard low56_7Cuts 14 16 = true
  := by decide +kernel

theorem low56_7Table : hardAll false 56 0 low56_7Hard = true := by decide +kernel

theorem low56_7Codes : codes false 56 0 low56_7Cuts = true := by decide +kernel

def low57_0Hard : List Nat := []

def low57_0Cuts : Marks := [([], [(187513, 3271264238, 20), (395282, 3270876035, 7)]),
  ([], [])]

theorem low57_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 361, byValue 12⟩ .low 14 5 9 3 57 19 14 14 [(0, 14)] low57_0Hard low57_0Cuts 0 2 = true
  := by decide +kernel

theorem low57_0Table : hardAll false 57 0 low57_0Hard = true := by decide +kernel

theorem low57_0Codes : codes false 57 0 low57_0Cuts = true := by decide +kernel

def low57_1Hard : List Nat := []

def low57_1Cuts : Marks := [([], []),
  ([], [(1614019, 3268923618, 29)])]

theorem low57_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 361, byValue 12⟩ .low 14 5 9 3 57 19 14 14 [(0, 14)] low57_1Hard low57_1Cuts 2 4 = true
  := by decide +kernel

theorem low57_1Table : hardAll false 57 0 low57_1Hard = true := by decide +kernel

theorem low57_1Codes : codes false 57 0 low57_1Cuts = true := by decide +kernel

def low57_2Hard : List Nat := []

def low57_2Cuts : Marks := [([], [(2359096, 3267948074, 16)]),
  ([], [])]

theorem low57_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 361, byValue 12⟩ .low 14 5 9 3 57 19 14 14 [(0, 14)] low57_2Hard low57_2Cuts 4 6 = true
  := by decide +kernel

theorem low57_2Table : hardAll false 57 0 low57_2Hard = true := by decide +kernel

theorem low57_2Codes : codes false 57 0 low57_2Cuts = true := by decide +kernel

def low57_3Hard : List Nat := []

def low57_3Cuts : Marks := [([], []),
  ([], [])]

theorem low57_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 361, byValue 12⟩ .low 14 5 9 3 57 19 14 14 [(0, 14)] low57_3Hard low57_3Cuts 6 8 = true
  := by decide +kernel

theorem low57_3Table : hardAll false 57 0 low57_3Hard = true := by decide +kernel

theorem low57_3Codes : codes false 57 0 low57_3Cuts = true := by decide +kernel

def low57_4Hard : List Nat := []

def low57_4Cuts : Marks := [([], []),
  ([], [(5170747, 3265232228, 4)])]

theorem low57_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 361, byValue 12⟩ .low 14 5 9 3 57 19 14 14 [(0, 14)] low57_4Hard low57_4Cuts 8 10 = true
  := by decide +kernel

theorem low57_4Table : hardAll false 57 0 low57_4Hard = true := by decide +kernel

theorem low57_4Codes : codes false 57 0 low57_4Cuts = true := by decide +kernel

def low57_5Hard : List Nat := []

def low57_5Cuts : Marks := [([], []),
  ([], [(6242964, 3264471405, 2)])]

theorem low57_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 361, byValue 12⟩ .low 14 5 9 3 57 19 14 14 [(0, 14)] low57_5Hard low57_5Cuts 10 12 = true
  := by decide +kernel

theorem low57_5Table : hardAll false 57 0 low57_5Hard = true := by decide +kernel

theorem low57_5Codes : codes false 57 0 low57_5Cuts = true := by decide +kernel

def low57_6Hard : List Nat := []

def low57_6Cuts : Marks := [([], [(6506991, 3264300859, 18)]),
  ([], [(7167665, 3263899463, 10)])]

theorem low57_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 361, byValue 12⟩ .low 14 5 9 3 57 19 14 14 [(0, 14)] low57_6Hard low57_6Cuts 12 14 = true
  := by decide +kernel

theorem low57_6Table : hardAll false 57 0 low57_6Hard = true := by decide +kernel

theorem low57_6Codes : codes false 57 0 low57_6Cuts = true := by decide +kernel

def low57_7Hard : List Nat := []

def low57_7Cuts : Marks := [([], []),
  ([], [])]

theorem low57_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 361, byValue 12⟩ .low 14 5 9 3 57 19 14 14 [(0, 14)] low57_7Hard low57_7Cuts 14 16 = true
  := by decide +kernel

theorem low57_7Table : hardAll false 57 0 low57_7Hard = true := by decide +kernel

theorem low57_7Codes : codes false 57 0 low57_7Cuts = true := by decide +kernel

def low58_0Hard : List Nat := []

def low58_0Cuts : Marks := [([(28, .cols (.cols .cell .cell) .cell)], []),
  ([], [])]

theorem low58_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 360, byValue 12⟩ .low 14 5 9 3 58 19 14 14 [(0, 12), (0, 13), (0, 14)] low58_0Hard
  low58_0Cuts 0 2 = true := by decide +kernel

theorem low58_0Table : hardAll false 58 0 low58_0Hard = true := by decide +kernel

theorem low58_0Codes : codes false 58 0 low58_0Cuts = true := by decide +kernel

def low58_1Hard : List Nat := []

def low58_1Cuts : Marks := [([], [(1079067, 3261400154, 30), (1147064, 3261294101, 25), (1422920, 3260878927, 9), (1553387, 3260690590, 1)]),
  ([], [])]

theorem low58_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 360, byValue 12⟩ .low 14 5 9 3 58 19 14 14 [(0, 14)] low58_1Hard low58_1Cuts 2 4 = true
  := by decide +kernel

theorem low58_1Table : hardAll false 58 0 low58_1Hard = true := by decide +kernel

theorem low58_1Codes : codes false 58 0 low58_1Cuts = true := by decide +kernel

def low58_2Hard : List Nat := []

def low58_2Cuts : Marks := [([], []),
  ([], [(2832012, 3259076487, 19)])]

theorem low58_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 360, byValue 12⟩ .low 14 5 9 3 58 19 14 14 [(0, 14)] low58_2Hard low58_2Cuts 4 6 = true
  := by decide +kernel

theorem low58_2Table : hardAll false 58 0 low58_2Hard = true := by decide +kernel

theorem low58_2Codes : codes false 58 0 low58_2Cuts = true := by decide +kernel

def low58_3Hard : List Nat := []

def low58_3Cuts : Marks := [([], [(3435526, 3258435824, 14)]),
  ([], [(3995932, 3257896792, 12), (4051391, 3257846087, 8), (4157956, 3257749914, 2)])]

theorem low58_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 360, byValue 12⟩ .low 14 5 9 3 58 19 14 14 [(0, 14)] low58_3Hard low58_3Cuts 6 8 = true
  := by decide +kernel

theorem low58_3Table : hardAll false 58 0 low58_3Hard = true := by decide +kernel

theorem low58_3Codes : codes false 58 0 low58_3Cuts = true := by decide +kernel

def low58_4Hard : List Nat := []

def low58_4Cuts : Marks := [([], []),
  ([], [(5191696, 3256895252, 3)])]

theorem low58_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 360, byValue 12⟩ .low 14 5 9 3 58 19 14 14 [(0, 14)] low58_4Hard low58_4Cuts 8 10 = true
  := by decide +kernel

theorem low58_4Table : hardAll false 58 0 low58_4Hard = true := by decide +kernel

theorem low58_4Codes : codes false 58 0 low58_4Cuts = true := by decide +kernel

def low58_5Hard : List Nat := []

def low58_5Cuts : Marks := [([], []),
  ([], [])]

theorem low58_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 360, byValue 12⟩ .low 14 5 9 3 58 19 14 14 [(0, 14)] low58_5Hard low58_5Cuts 10 12 = true
  := by decide +kernel

theorem low58_5Table : hardAll false 58 0 low58_5Hard = true := by decide +kernel

theorem low58_5Codes : codes false 58 0 low58_5Cuts = true := by decide +kernel

def low58_6Hard : List Nat := []

def low58_6Cuts : Marks := [([], [(6651511, 3255888242, 10)]),
  ([], [(6845422, 3255768984, 30)])]

theorem low58_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 360, byValue 12⟩ .low 14 5 9 3 58 19 14 14 [(0, 14)] low58_6Hard low58_6Cuts 12 14 = true
  := by decide +kernel

theorem low58_6Table : hardAll false 58 0 low58_6Hard = true := by decide +kernel

theorem low58_6Codes : codes false 58 0 low58_6Cuts = true := by decide +kernel

def low58_7Hard : List Nat := []

def low58_7Cuts : Marks := [([], []),
  ([], [])]

theorem low58_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 360, byValue 12⟩ .low 14 5 9 3 58 19 14 14 [(0, 14)] low58_7Hard low58_7Cuts 14 16 = true
  := by decide +kernel

theorem low58_7Table : hardAll false 58 0 low58_7Hard = true := by decide +kernel

theorem low58_7Codes : codes false 58 0 low58_7Cuts = true := by decide +kernel

def low59_0Hard : List Nat := []

def low59_0Cuts : Marks := [([], [(133383, 3254786541, 23), (296416, 3254482670, 13), (296538, 3254482443, 13)]),
  ([], [(755855, 3253667105, 17)])]

theorem low59_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 359, byValue 12⟩ .low 14 5 9 3 59 19 14 14 [(0, 14)] low59_0Hard low59_0Cuts 0 2 = true
  := by decide +kernel

theorem low59_0Table : hardAll false 59 0 low59_0Hard = true := by decide +kernel

theorem low59_0Codes : codes false 59 0 low59_0Cuts = true := by decide +kernel

def low59_1Hard : List Nat := []

def low59_1Cuts : Marks := [([], []),
  ([], [])]

theorem low59_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 359, byValue 12⟩ .low 14 5 9 3 59 19 14 14 [(0, 14)] low59_1Hard low59_1Cuts 2 4 = true
  := by decide +kernel

theorem low59_1Table : hardAll false 59 0 low59_1Hard = true := by decide +kernel

theorem low59_1Codes : codes false 59 0 low59_1Cuts = true := by decide +kernel

def low59_2Hard : List Nat := []

def low59_2Cuts : Marks := [([], []),
  ([], [])]

theorem low59_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 359, byValue 12⟩ .low 14 5 9 3 59 19 14 14 [(0, 14)] low59_2Hard low59_2Cuts 4 6 = true
  := by decide +kernel

theorem low59_2Table : hardAll false 59 0 low59_2Hard = true := by decide +kernel

theorem low59_2Codes : codes false 59 0 low59_2Cuts = true := by decide +kernel

def low59_3Hard : List Nat := []

def low59_3Cuts : Marks := [([], [(3217191, 3250395643, 27)]),
  ([], [(3709328, 3249900859, 29), (3849021, 3249767646, 21), (4076951, 3249556678, 7), (4082893, 3249551281, 6)])]

theorem low59_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 359, byValue 12⟩ .low 14 5 9 3 59 19 14 14 [(0, 14)] low59_3Hard low59_3Cuts 6 8 = true
  := by decide +kernel

theorem low59_3Table : hardAll false 59 0 low59_3Hard = true := by decide +kernel

theorem low59_3Codes : codes false 59 0 low59_3Cuts = true := by decide +kernel

def low59_4Hard : List Nat := []

def low59_4Cuts : Marks := [([], []),
  ([], [])]

theorem low59_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 359, byValue 12⟩ .low 14 5 9 3 59 19 14 14 [(0, 14)] low59_4Hard low59_4Cuts 8 10 = true
  := by decide +kernel

theorem low59_4Table : hardAll false 59 0 low59_4Hard = true := by decide +kernel

theorem low59_4Codes : codes false 59 0 low59_4Cuts = true := by decide +kernel

def low59_5Hard : List Nat := []

def low59_5Cuts : Marks := [([], [(5245537, 3248585495, 31)]),
  ([], [])]

theorem low59_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 359, byValue 12⟩ .low 14 5 9 3 59 19 14 14 [(0, 14)] low59_5Hard low59_5Cuts 10 12 = true
  := by decide +kernel

theorem low59_5Table : hardAll false 59 0 low59_5Hard = true := by decide +kernel

theorem low59_5Codes : codes false 59 0 low59_5Cuts = true := by decide +kernel

def low59_6Hard : List Nat := []

def low59_6Cuts : Marks := [([], []),
  ([], [(6923217, 3247449498, 25), (6962530, 3247425842, 23), (7078155, 3247356964, 15)])]

theorem low59_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 359, byValue 12⟩ .low 14 5 9 3 59 19 14 14 [(0, 14)] low59_6Hard low59_6Cuts 12 14 = true
  := by decide +kernel

theorem low59_6Table : hardAll false 59 0 low59_6Hard = true := by decide +kernel

theorem low59_6Codes : codes false 59 0 low59_6Cuts = true := by decide +kernel

def low59_7Hard : List Nat := []

def low59_7Cuts : Marks := [([], [(7638112, 3247037385, 13)]),
  ([], [])]

theorem low59_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 359, byValue 12⟩ .low 14 5 9 3 59 19 14 14 [(0, 14)] low59_7Hard low59_7Cuts 14 16 = true
  := by decide +kernel

theorem low59_7Table : hardAll false 59 0 low59_7Hard = true := by decide +kernel

theorem low59_7Codes : codes false 59 0 low59_7Cuts = true := by decide +kernel

def low60_0Hard : List Nat := []

def low60_0Cuts : Marks := [([], [(411254, 3246104511, 6), (466209, 3246004611, 3), (500715, 3245942511, 1)]),
  ([], [])]

theorem low60_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 358, byValue 34⟩ .low 14 5 9 3 60 19 14 14 [(0, 14)] low60_0Hard low60_0Cuts 0 2 = true
  := by decide +kernel

theorem low60_0Table : hardAll false 60 0 low60_0Hard = true := by decide +kernel

theorem low60_0Codes : codes false 60 0 low60_0Cuts = true := by decide +kernel

def low60_1Hard : List Nat := []

def low60_1Cuts : Marks := [([], [(1188668, 3244797227, 23), (1210777, 3244763126, 22), (1477697, 3244363390, 5), (1512934, 3244312218, 3)]),
  ([], [])]

theorem low60_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 358, byValue 34⟩ .low 14 5 9 3 60 19 14 14 [(0, 14)] low60_1Hard low60_1Cuts 2 4 = true
  := by decide +kernel

theorem low60_1Table : hardAll false 60 0 low60_1Hard = true := by decide +kernel

theorem low60_1Codes : codes false 60 0 low60_1Cuts = true := by decide +kernel

def low60_2Hard : List Nat := []

def low60_2Cuts : Marks := [([], [(2326093, 3243224125, 18), (2365625, 3243175388, 15)]),
  ([], [(2729231, 3242743219, 25), (2989357, 3242450836, 9)])]

theorem low60_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 358, byValue 34⟩ .low 14 5 9 3 60 19 14 14 [(0, 14)] low60_2Hard low60_2Cuts 4 6 = true
  := by decide +kernel

theorem low60_2Table : hardAll false 60 0 low60_2Hard = true := by decide +kernel

theorem low60_2Codes : codes false 60 0 low60_2Cuts = true := by decide +kernel

def low60_3Hard : List Nat := []

def low60_3Cuts : Marks := [([], [(3203928, 3242219440, 28)]),
  ([], [])]

theorem low60_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 358, byValue 34⟩ .low 14 5 9 3 60 19 14 14 [(0, 14)] low60_3Hard low60_3Cuts 6 8 = true
  := by decide +kernel

theorem low60_3Table : hardAll false 60 0 low60_3Hard = true := by decide +kernel

theorem low60_3Codes : codes false 60 0 low60_3Cuts = true := by decide +kernel

def low60_4Hard : List Nat := []

def low60_4Cuts : Marks := [([], []),
  ([], [])]

theorem low60_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 358, byValue 34⟩ .low 14 5 9 3 60 19 14 14 [(0, 14)] low60_4Hard low60_4Cuts 8 10 = true
  := by decide +kernel

theorem low60_4Table : hardAll false 60 0 low60_4Hard = true := by decide +kernel

theorem low60_4Codes : codes false 60 0 low60_4Cuts = true := by decide +kernel

def low60_5Hard : List Nat := []

def low60_5Cuts : Marks := [([], [(5625336, 3240094483, 8)]),
  ([], [])]

theorem low60_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 358, byValue 34⟩ .low 14 5 9 3 60 19 14 14 [(0, 14)] low60_5Hard low60_5Cuts 10 12 = true
  := by decide +kernel

theorem low60_5Table : hardAll false 60 0 low60_5Hard = true := by decide +kernel

theorem low60_5Codes : codes false 60 0 low60_5Cuts = true := by decide +kernel

def low60_6Hard : List Nat := []

def low60_6Cuts : Marks := [([], []),
  ([], [(7103101, 3239120168, 14)])]

theorem low60_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 358, byValue 34⟩ .low 14 5 9 3 60 19 14 14 [(0, 14)] low60_6Hard low60_6Cuts 12 14 = true
  := by decide +kernel

theorem low60_6Table : hardAll false 60 0 low60_6Hard = true := by decide +kernel

theorem low60_6Codes : codes false 60 0 low60_6Cuts = true := by decide +kernel

def low60_7Hard : List Nat := []

def low60_7Cuts : Marks := [([], [(7719261, 3238765915, 8), (7772530, 3238736534, 5)]),
  ([], [(7946251, 3238642027, 26)])]

theorem low60_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 358, byValue 34⟩ .low 14 5 9 3 60 19 14 14 [(0, 14)] low60_7Hard low60_7Cuts 14 16 = true
  := by decide +kernel

theorem low60_7Table : hardAll false 60 0 low60_7Hard = true := by decide +kernel

theorem low60_7Codes : codes false 60 0 low60_7Cuts = true := by decide +kernel

def low61_0Hard : List Nat := []

def low61_0Cuts : Marks := [([(17, .cols .cell .cell)], [(187395, 3238222694, 20)]),
  ([], [(536148, 3237786397, 31)])]

theorem low61_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 357, byValue 34⟩ .low 14 5 9 3 61 19 14 14 [(0, 13), (0, 14)] low61_0Hard low61_0Cuts 0 2
  = true := by decide +kernel

theorem low61_0Table : hardAll false 61 0 low61_0Hard = true := by decide +kernel

theorem low61_0Codes : codes false 61 0 low61_0Cuts = true := by decide +kernel

def low61_1Hard : List Nat := []

def low61_1Cuts : Marks := [([], [(1410096, 3236342697, 9), (1497405, 3236212165, 4), (1544453, 3236142751, 1)]),
  ([], [(1825257, 3235741416, 16), (1972207, 3235539831, 7)])]

theorem low61_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 357, byValue 34⟩ .low 14 5 9 3 61 19 14 14 [(0, 14)] low61_1Hard low61_1Cuts 2 4 = true
  := by decide +kernel

theorem low61_1Table : hardAll false 61 0 low61_1Hard = true := by decide +kernel

theorem low61_1Codes : codes false 61 0 low61_1Cuts = true := by decide +kernel

def low61_2Hard : List Nat := []

def low61_2Cuts : Marks := [([], [(2318931, 3235085519, 18)]),
  ([], [(2887931, 3234398775, 15), (3038743, 3234227867, 6), (3073364, 3234189247, 4)])]

theorem low61_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 357, byValue 34⟩ .low 14 5 9 3 61 19 14 14 [(0, 14)] low61_2Hard low61_2Cuts 4 6 = true
  := by decide +kernel

theorem low61_2Table : hardAll false 61 0 low61_2Hard = true := by decide +kernel

theorem low61_2Codes : codes false 61 0 low61_2Cuts = true := by decide +kernel

def low61_3Hard : List Nat := []

def low61_3Cuts : Marks := [([], [(3194667, 3234055694, 29), (3472685, 3233759563, 12), (3558881, 3233670454, 6)]),
  ([], [(3769078, 3233458265, 25)])]

theorem low61_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 357, byValue 34⟩ .low 14 5 9 3 61 19 14 14 [(0, 14)] low61_3Hard low61_3Cuts 6 8 = true
  := by decide +kernel

theorem low61_3Table : hardAll false 61 0 low61_3Hard = true := by decide +kernel

theorem low61_3Codes : codes false 61 0 low61_3Cuts = true := by decide +kernel

def low61_4Hard : List Nat := [5187205]

def low61_4Cuts : Marks := [([], []),
  ([], [])]

theorem low61_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 357, byValue 34⟩ .low 14 5 9 3 61 19 14 14 [(0, 14)] low61_4Hard low61_4Cuts 8 10 = true
  := by decide +kernel

theorem low61_4Table : hardAll false 61 0 low61_4Hard = true := by decide +kernel

theorem low61_4Codes : codes false 61 0 low61_4Cuts = true := by decide +kernel

def low61_5Hard : List Nat := []

def low61_5Cuts : Marks := [([], [(5502333, 3231944729, 16), (5551441, 3231907109, 13)]),
  ([], [(5864132, 3231673373, 26)])]

theorem low61_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 357, byValue 34⟩ .low 14 5 9 3 61 19 14 14 [(0, 14)] low61_5Hard low61_5Cuts 10 12 = true
  := by decide +kernel

theorem low61_5Table : hardAll false 61 0 low61_5Hard = true := by decide +kernel

theorem low61_5Codes : codes false 61 0 low61_5Cuts = true := by decide +kernel

def low61_6Hard : List Nat := []

def low61_6Cuts : Marks := [([], [(6419030, 3231281781, 24)]),
  ([], [])]

theorem low61_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 357, byValue 34⟩ .low 14 5 9 3 61 19 14 14 [(0, 14)] low61_6Hard low61_6Cuts 12 14 = true
  := by decide +kernel

theorem low61_6Table : hardAll false 61 0 low61_6Hard = true := by decide +kernel

theorem low61_6Codes : codes false 61 0 low61_6Cuts = true := by decide +kernel

def low61_7Hard : List Nat := []

def low61_7Cuts : Marks := [([], [(7353136, 3230681956, 31), (7418556, 3230642465, 27), (7692059, 3230480658, 10)]),
  ([], [])]

theorem low61_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 357, byValue 34⟩ .low 14 5 9 3 61 19 14 14 [(0, 14)] low61_7Hard low61_7Cuts 14 16 = true
  := by decide +kernel

theorem low61_7Table : hardAll false 61 0 low61_7Hard = true := by decide +kernel

theorem low61_7Codes : codes false 61 0 low61_7Cuts = true := by decide +kernel

def low62_0Hard : List Nat := []

def low62_0Cuts : Marks := [([], [(43541, 3230044513, 29), (95171, 3229989870, 26), (123279, 3229960384, 24), (350826, 3229728239, 10), (477937, 3229592768, 2)]),
  ([], [(586278, 3229385223, 28), (881173, 3228843273, 10)])]

theorem low62_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 356, byValue 34⟩ .low 14 5 9 3 62 19 14 14 [(0, 14)] low62_0Hard low62_0Cuts 0 2 = true
  := by decide +kernel

theorem low62_0Table : hardAll false 62 0 low62_0Hard = true := by decide +kernel

theorem low62_0Codes : codes false 62 0 low62_0Cuts = true := by decide +kernel

def low62_1Hard : List Nat := []

def low62_1Cuts : Marks := [([], [(1234853, 3228234149, 20), (1393289, 3227974556, 10), (1521807, 3227769630, 3)]),
  ([], [(1643329, 3227580326, 27), (1655167, 3227562111, 26), (2063689, 3226956852, 2)])]

theorem low62_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 356, byValue 34⟩ .low 14 5 9 3 62 19 14 14 [(0, 14)] low62_1Hard low62_1Cuts 2 4 = true
  := by decide +kernel

theorem low62_1Table : hardAll false 62 0 low62_1Hard = true := by decide +kernel

theorem low62_1Codes : codes false 62 0 low62_1Cuts = true := by decide +kernel

def low62_2Hard : List Nat := []

def low62_2Cuts : Marks := [([], [(2541284, 3226302085, 4), (2596944, 3226229170, 1)]),
  ([(19, .cols .cell .cell)], [(2708377, 3226085195, 26), (2769923, 3226006801, 22), (2843259, 3225914410, 18), (3042809, 3225668472, 6)])]

theorem low62_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 356, byValue 34⟩ .low 14 5 9 3 62 19 14 14 [(0, 13), (0, 14)] low62_2Hard low62_2Cuts 4 6
  = true := by decide +kernel

theorem low62_2Table : hardAll false 62 0 low62_2Hard = true := by decide +kernel

theorem low62_2Codes : codes false 62 0 low62_2Cuts = true := by decide +kernel

def low62_3Hard : List Nat := []

def low62_3Cuts : Marks := [([], [(3445499, 3225195135, 13)]),
  ([], [])]

theorem low62_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 356, byValue 34⟩ .low 14 5 9 3 62 19 14 14 [(0, 14)] low62_3Hard low62_3Cuts 6 8 = true
  := by decide +kernel

theorem low62_3Table : hardAll false 62 0 low62_3Hard = true := by decide +kernel

theorem low62_3Codes : codes false 62 0 low62_3Cuts = true := by decide +kernel

def low62_4Hard : List Nat := [4896386]

def low62_4Cuts : Marks := [([], [(4242881, 3224338585, 29), (4447943, 3224133783, 16), (4521829, 3224061417, 12)]),
  ([], [(4905344, 3223697322, 20), (5183097, 3223445073, 3), (5231161, 3223402349, 0)])]

theorem low62_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 356, byValue 34⟩ .low 14 5 9 3 62 19 14 14 [(0, 14)] low62_4Hard low62_4Cuts 8 10 = true
  := by decide +kernel

theorem low62_4Table : hardAll false 62 0 low62_4Hard = true := by decide +kernel

theorem low62_4Codes : codes false 62 0 low62_4Cuts = true := by decide +kernel

def low62_5Hard : List Nat := []

def low62_5Cuts : Marks := [([], [(5569233, 3223109187, 12), (5735207, 3222969798, 1)]),
  ([], [])]

theorem low62_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 356, byValue 34⟩ .low 14 5 9 3 62 19 14 14 [(0, 14)] low62_5Hard low62_5Cuts 10 12 = true
  := by decide +kernel

theorem low62_5Table : hardAll false 62 0 low62_5Hard = true := by decide +kernel

theorem low62_5Codes : codes false 62 0 low62_5Cuts = true := by decide +kernel

def low62_6Hard : List Nat := []

def low62_6Cuts : Marks := [([], [(6543428, 3222330054, 16), (6674786, 3222231757, 8)]),
  ([], [(7196837, 3221855370, 8)])]

theorem low62_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 356, byValue 34⟩ .low 14 5 9 3 62 19 14 14 [(0, 14)] low62_6Hard low62_6Cuts 12 14 = true
  := by decide +kernel

theorem low62_6Table : hardAll false 62 0 low62_6Hard = true := by decide +kernel

theorem low62_6Codes : codes false 62 0 low62_6Cuts = true := by decide +kernel

def low62_7Hard : List Nat := []

def low62_7Cuts : Marks := [([], [(7478022, 3221661546, 23)]),
  ([(15, .cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) .cell)], [(8274795, 3221060600, 6), (8339540, 3220980059, 2), (8374538,
  3220936742, 0), (8376042, 3220934884, 0)])]

theorem low62_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 356, byValue 34⟩ .low 14 5 9 3 62 19 14 14 [(0, 9), (0, 10), (0, 11), (0, 12), (0, 13),
  (0, 14)] low62_7Hard low62_7Cuts 14 16 = true := by decide +kernel

theorem low62_7Table : hardAll false 62 0 low62_7Hard = true := by decide +kernel

theorem low62_7Codes : codes false 62 0 low62_7Cuts = true := by decide +kernel

def low63_0Hard : List Nat := []

def low63_0Cuts : Marks := [([], [(135625, 3220589273, 23), (215092, 3220399975, 18), (409638, 3219948819, 6), (485119, 3219778290, 2)]),
  ([], [(772773, 3219150188, 16), (871618, 3218941938, 10)])]

theorem low63_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 355, byValue 34⟩ .low 14 5 9 3 63 19 14 14 [(0, 14)] low63_0Hard low63_0Cuts 0 2 = true
  := by decide +kernel

theorem low63_0Table : hardAll false 63 0 low63_0Hard = true := by decide +kernel

theorem low63_0Codes : codes false 63 0 low63_0Cuts = true := by decide +kernel

def low63_1Hard : List Nat := []

def low63_1Cuts : Marks := [([], [(1237268, 3218202752, 20), (1552778, 3217601412, 1), (1561188, 3217585815, 0)]),
  ([], [(1693895, 3217342541, 24), (1721080, 3217293355, 22), (1785941, 3217176873, 18)])]

theorem low63_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 355, byValue 34⟩ .low 14 5 9 3 63 19 14 14 [(0, 14)] low63_1Hard low63_1Cuts 2 4 = true
  := by decide +kernel

theorem low63_1Table : hardAll false 63 0 low63_1Hard = true := by decide +kernel

theorem low63_1Codes : codes false 63 0 low63_1Cuts = true := by decide +kernel

def low63_2Hard : List Nat := []

def low63_2Cuts : Marks := [([], [(2247927, 3216381018, 22), (2446367, 3216056211, 10)]),
  ([], [(2931257, 3215301498, 13)])]

theorem low63_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 355, byValue 34⟩ .low 14 5 9 3 63 19 14 14 [(0, 14)] low63_2Hard low63_2Cuts 4 6 = true
  := by decide +kernel

theorem low63_2Table : hardAll false 63 0 low63_2Hard = true := by decide +kernel

theorem low63_2Codes : codes false 63 0 low63_2Cuts = true := by decide +kernel

def low63_3Hard : List Nat := []

def low63_3Cuts : Marks := [([], []),
  ([], [(4116952, 3213655902, 4)])]

theorem low63_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 355, byValue 34⟩ .low 14 5 9 3 63 19 14 14 [(0, 14)] low63_3Hard low63_3Cuts 6 8 = true
  := by decide +kernel

theorem low63_3Table : hardAll false 63 0 low63_3Hard = true := by decide +kernel

theorem low63_3Codes : codes false 63 0 low63_3Cuts = true := by decide +kernel

def low63_4Hard : List Nat := []

def low63_4Cuts : Marks := [([], []),
  ([], [(5241804, 3211775711, 0)])]

theorem low63_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 355, byValue 34⟩ .low 14 5 9 3 63 19 14 14 [(0, 14)] low63_4Hard low63_4Cuts 8 10 = true
  := by decide +kernel

theorem low63_4Table : hardAll false 63 0 low63_4Hard = true := by decide +kernel

theorem low63_4Codes : codes false 63 0 low63_4Cuts = true := by decide +kernel

def low63_5Hard : List Nat := []

def low63_5Cuts : Marks := [([], [(5293466, 3211660037, 28), (5339466, 3211557604, 26), (5377700, 3211472864, 23), (5684295, 3210806125, 5)]),
  ([], [(5774175, 3210614853, 31), (5793236, 3210574526, 30), (5983197, 3210177092, 18), (6104511, 3209927425, 11), (6239623, 3209653057, 3)])]

theorem low63_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 355, byValue 34⟩ .low 14 5 9 3 63 19 14 14 [(0, 14)] low63_5Hard low63_5Cuts 10 12 = true
  := by decide +kernel

theorem low63_5Table : hardAll false 63 0 low63_5Hard = true := by decide +kernel

theorem low63_5Codes : codes false 63 0 low63_5Cuts = true := by decide +kernel

def low63_6Hard : List Nat := []

def low63_6Cuts : Marks := [([], []),
  ([], [])]

theorem low63_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 355, byValue 34⟩ .low 14 5 9 3 63 19 14 14 [(0, 14)] low63_6Hard low63_6Cuts 12 14 = true
  := by decide +kernel

theorem low63_6Table : hardAll false 63 0 low63_6Hard = true := by decide +kernel

theorem low63_6Codes : codes false 63 0 low63_6Cuts = true := by decide +kernel

def low63_7Hard : List Nat := []

def low63_7Cuts : Marks := [([], [(7394589, 3207453613, 28), (7486819, 3207288342, 23), (7504518, 3207256790, 21)]),
  ([], [(7958803, 3206464270, 26), (8179547, 3206090779, 12), (8203343, 3206050952, 11)])]

theorem low63_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 355, byValue 34⟩ .low 14 5 9 3 63 19 14 14 [(0, 14)] low63_7Hard low63_7Cuts 14 16 = true
  := by decide +kernel

theorem low63_7Table : hardAll false 63 0 low63_7Hard = true := by decide +kernel

theorem low63_7Codes : codes false 63 0 low63_7Cuts = true := by decide +kernel

def left19_0Hard : List Nat := [0, 91312, 432403, 511045, 638128, 791172, 981571]

def left19_0Cuts : Marks := [([(32, .cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) .cell)
  .cell) .cell) .cell) .cell) .cell) .cell) .cell) .cell) .cell)], []),
  ([], [])]

theorem left19_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 399, byValue 12⟩ .left 14 5 8 3 19 19 14 14 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0,
  5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] left19_0Hard left19_0Cuts 0 2 = true := by decide +kernel

theorem left19_0Table : tinyAll true 19 left19_0Hard = true := by decide +kernel

def left19_1Hard : List Nat := [1087753, 1101441, 1223595, 1372421, 1498063, 1599385, 1829551]

def left19_1Cuts : Marks := [([], []),
  ([], [])]

theorem left19_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 399, byValue 12⟩ .left 14 5 8 3 19 19 14 14 [(0, 14)] left19_1Hard left19_1Cuts 2 4 =
  true := by decide +kernel

theorem left19_1Table : tinyAll true 19 left19_1Hard = true := by decide +kernel

def left19_2Hard : List Nat := [2102225, 2153937, 2247927, 2507935, 2583428, 2796204, 2853857, 2954087, 3035016]

def left19_2Cuts : Marks := [([], []),
  ([], [])]

theorem left19_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 399, byValue 12⟩ .left 14 5 8 3 19 19 14 14 [(0, 14)] left19_2Hard left19_2Cuts 4 6 =
  true := by decide +kernel

theorem left19_2Table : tinyAll true 19 left19_2Hard = true := by decide +kernel

def left19_3Hard : List Nat := [3275152, 3689107]

def left19_3Cuts : Marks := [([], []),
  ([], [])]

theorem left19_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 399, byValue 12⟩ .left 14 5 8 3 19 19 14 14 [(0, 14)] left19_3Hard left19_3Cuts 6 8 =
  true := by decide +kernel

theorem left19_3Table : tinyAll true 19 left19_3Hard = true := by decide +kernel

end AsIf.Digamma
