import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades low39, low40, low41, low42, low43, low44, low45, low46, low47, low48. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def low39_7Hard : List Nat := []

def low39_7Cuts : Marks := [([], []),
  ([], [])]

theorem low39_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 379, byValue 12⟩ .low 14 5 9 3 39 19 14 14 [(0, 14)] low39_7Hard low39_7Cuts 14 16 = true
  := by decide +kernel

theorem low39_7Table : hardAll false 39 0 low39_7Hard = true := by decide +kernel

theorem low39_7Codes : codes false 39 0 low39_7Cuts = true := by decide +kernel

def low40_0Hard : List Nat := []

def low40_0Cuts : Marks := [([], [(258462, 3413661984, 16), (475697, 3413263119, 2)]),
  ([], [(848692, 3412622022, 12)])]

theorem low40_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 378, byValue 12⟩ .low 14 5 9 3 40 19 14 14 [(0, 14)] low40_0Hard low40_0Cuts 0 2 = true
  := by decide +kernel

theorem low40_0Table : hardAll false 40 0 low40_0Hard = true := by decide +kernel

theorem low40_0Codes : codes false 40 0 low40_0Cuts = true := by decide +kernel

def low40_1Hard : List Nat := []

def low40_1Cuts : Marks := [([], [(1482277, 3411644079, 5), (1534354, 3411569252, 2)]),
  ([], [(1780731, 3411225634, 19), (1819822, 3411172640, 16)])]

theorem low40_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 378, byValue 12⟩ .low 14 5 9 3 40 19 14 14 [(0, 14)] low40_1Hard low40_1Cuts 2 4 = true
  := by decide +kernel

theorem low40_1Table : hardAll false 40 0 low40_1Hard = true := by decide +kernel

theorem low40_1Codes : codes false 40 0 low40_1Cuts = true := by decide +kernel

def low40_2Hard : List Nat := []

def low40_2Cuts : Marks := [([], []),
  ([], [(2799232, 3409965746, 21)])]

theorem low40_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 378, byValue 12⟩ .low 14 5 9 3 40 19 14 14 [(0, 14)] low40_2Hard low40_2Cuts 4 6 = true
  := by decide +kernel

theorem low40_2Table : hardAll false 40 0 low40_2Hard = true := by decide +kernel

theorem low40_2Codes : codes false 40 0 low40_2Cuts = true := by decide +kernel

def low40_3Hard : List Nat := []

def low40_3Cuts : Marks := [([], [(3182657, 3409548911, 29)]),
  ([], [(3690648, 3409037413, 30), (3879624, 3408857941, 19)])]

theorem low40_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 378, byValue 12⟩ .low 14 5 9 3 40 19 14 14 [(0, 14)] low40_3Hard low40_3Cuts 6 8 = true
  := by decide +kernel

theorem low40_3Table : hardAll false 40 0 low40_3Hard = true := by decide +kernel

theorem low40_3Codes : codes false 40 0 low40_3Cuts = true := by decide +kernel

def low40_4Hard : List Nat := []

def low40_4Cuts : Marks := [([], []),
  ([], [(4808112, 3408050821, 26), (4896269, 3407980053, 21)])]

theorem low40_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 378, byValue 12⟩ .low 14 5 9 3 40 19 14 14 [(0, 14)] low40_4Hard low40_4Cuts 8 10 = true
  := by decide +kernel

theorem low40_4Table : hardAll false 40 0 low40_4Hard = true := by decide +kernel

theorem low40_4Codes : codes false 40 0 low40_4Cuts = true := by decide +kernel

def low40_5Hard : List Nat := []

def low40_5Cuts : Marks := [([], []),
  ([], [])]

theorem low40_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 378, byValue 12⟩ .low 14 5 9 3 40 19 14 14 [(0, 14)] low40_5Hard low40_5Cuts 10 12 = true
  := by decide +kernel

theorem low40_5Table : hardAll false 40 0 low40_5Hard = true := by decide +kernel

theorem low40_5Codes : codes false 40 0 low40_5Cuts = true := by decide +kernel

def low40_6Hard : List Nat := []

def low40_6Cuts : Marks := [([], [(6484815, 3406848588, 20)]),
  ([], [])]

theorem low40_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 378, byValue 12⟩ .low 14 5 9 3 40 19 14 14 [(0, 14)] low40_6Hard low40_6Cuts 12 14 = true
  := by decide +kernel

theorem low40_6Table : hardAll false 40 0 low40_6Hard = true := by decide +kernel

theorem low40_6Codes : codes false 40 0 low40_6Cuts = true := by decide +kernel

def low40_7Hard : List Nat := []

def low40_7Cuts : Marks := [([], []),
  ([], [])]

theorem low40_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 378, byValue 12⟩ .low 14 5 9 3 40 19 14 14 [(0, 14)] low40_7Hard low40_7Cuts 14 16 = true
  := by decide +kernel

theorem low40_7Table : hardAll false 40 0 low40_7Hard = true := by decide +kernel

theorem low40_7Codes : codes false 40 0 low40_7Cuts = true := by decide +kernel

def low41_0Hard : List Nat := []

def low41_0Cuts : Marks := [([(32, .cols .cell .cell)], [(11474, 3405751933, 31), (204052, 3405376436, 19), (314961, 3405167723, 12), (510717, 3404812033, 0)]),
  ([], [(868020, 3404201602, 11), (950297, 3404067653, 5)])]

theorem low41_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 377, byValue 12⟩ .low 14 5 9 3 41 19 14 14 [(0, 13), (0, 14)] low41_0Hard low41_0Cuts 0 2
  = true := by decide +kernel

theorem low41_0Table : hardAll false 41 0 low41_0Hard = true := by decide +kernel

theorem low41_0Codes : codes false 41 0 low41_0Cuts = true := by decide +kernel

def low41_1Hard : List Nat := []

def low41_1Cuts : Marks := [([], [(1214118, 3403653627, 21), (1449565, 3403302880, 7)]),
  ([], [])]

theorem low41_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 377, byValue 12⟩ .low 14 5 9 3 41 19 14 14 [(0, 14)] low41_1Hard low41_1Cuts 2 4 = true
  := by decide +kernel

theorem low41_1Table : hardAll false 41 0 low41_1Hard = true := by decide +kernel

theorem low41_1Codes : codes false 41 0 low41_1Cuts = true := by decide +kernel

def low41_2Hard : List Nat := []

def low41_2Cuts : Marks := [([], []),
  ([], [(2881865, 3401484907, 16)])]

theorem low41_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 377, byValue 12⟩ .low 14 5 9 3 41 19 14 14 [(0, 14)] low41_2Hard low41_2Cuts 4 6 = true
  := by decide +kernel

theorem low41_2Table : hardAll false 41 0 low41_2Hard = true := by decide +kernel

theorem low41_2Codes : codes false 41 0 low41_2Cuts = true := by decide +kernel

def low41_3Hard : List Nat := []

def low41_3Cuts : Marks := [([], []),
  ([], [(4113326, 3400254891, 4)])]

theorem low41_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 377, byValue 12⟩ .low 14 5 9 3 41 19 14 14 [(0, 14)] low41_3Hard low41_3Cuts 6 8 = true
  := by decide +kernel

theorem low41_3Table : hardAll false 41 0 low41_3Hard = true := by decide +kernel

theorem low41_3Codes : codes false 41 0 low41_3Cuts = true := by decide +kernel

def low41_4Hard : List Nat := []

def low41_4Cuts : Marks := [([], [(4602781, 3399830769, 7)]),
  ([], [])]

theorem low41_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 377, byValue 12⟩ .low 14 5 9 3 41 19 14 14 [(0, 14)] low41_4Hard low41_4Cuts 8 10 = true
  := by decide +kernel

theorem low41_4Table : hardAll false 41 0 low41_4Hard = true := by decide +kernel

theorem low41_4Codes : codes false 41 0 low41_4Cuts = true := by decide +kernel

def low41_5Hard : List Nat := []

def low41_5Cuts : Marks := [([], [(5530327, 3399108858, 14)]),
  ([], [])]

theorem low41_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 377, byValue 12⟩ .low 14 5 9 3 41 19 14 14 [(0, 14)] low41_5Hard low41_5Cuts 10 12 = true
  := by decide +kernel

theorem low41_5Table : hardAll false 41 0 low41_5Hard = true := by decide +kernel

theorem low41_5Codes : codes false 41 0 low41_5Cuts = true := by decide +kernel

def low41_6Hard : List Nat := []

def low41_6Cuts : Marks := [([], []),
  ([], [])]

theorem low41_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 377, byValue 12⟩ .low 14 5 9 3 41 19 14 14 [(0, 14)] low41_6Hard low41_6Cuts 12 14 = true
  := by decide +kernel

theorem low41_6Table : hardAll false 41 0 low41_6Hard = true := by decide +kernel

theorem low41_6Codes : codes false 41 0 low41_6Cuts = true := by decide +kernel

def low41_7Hard : List Nat := []

def low41_7Cuts : Marks := [([], []),
  ([(1, .cols .cell .cell)], [(8296842, 3397432376, 5)])]

theorem low41_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 377, byValue 12⟩ .low 14 5 9 3 41 19 14 14 [(0, 13), (0, 14)] low41_7Hard low41_7Cuts 14
  16 = true := by decide +kernel

theorem low41_7Table : hardAll false 41 0 low41_7Hard = true := by decide +kernel

theorem low41_7Codes : codes false 41 0 low41_7Cuts = true := by decide +kernel

def low42_0Hard : List Nat := []

def low42_0Cuts : Marks := [([], [(175467, 3397042498, 21)]),
  ([], [(902213, 3395757040, 8)])]

theorem low42_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 376, byValue 12⟩ .low 14 5 9 3 42 19 14 14 [(0, 14)] low42_0Hard low42_0Cuts 0 2 = true
  := by decide +kernel

theorem low42_0Table : hardAll false 42 0 low42_0Hard = true := by decide +kernel

theorem low42_0Codes : codes false 42 0 low42_0Cuts = true := by decide +kernel

def low42_1Hard : List Nat := []

def low42_1Cuts : Marks := [([], [(1201997, 3395283543, 22), (1462728, 3394895158, 6)]),
  ([], [])]

theorem low42_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 376, byValue 12⟩ .low 14 5 9 3 42 19 14 14 [(0, 14)] low42_1Hard low42_1Cuts 2 4 = true
  := by decide +kernel

theorem low42_1Table : hardAll false 42 0 low42_1Hard = true := by decide +kernel

theorem low42_1Codes : codes false 42 0 low42_1Cuts = true := by decide +kernel

def low42_2Hard : List Nat := []

def low42_2Cuts : Marks := [([], []),
  ([], [])]

theorem low42_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 376, byValue 12⟩ .low 14 5 9 3 42 19 14 14 [(0, 14)] low42_2Hard low42_2Cuts 4 6 = true
  := by decide +kernel

theorem low42_2Table : hardAll false 42 0 low42_2Hard = true := by decide +kernel

theorem low42_2Codes : codes false 42 0 low42_2Cuts = true := by decide +kernel

def low42_3Hard : List Nat := []

def low42_3Cuts : Marks := [([], [(3539637, 3392407701, 7), (3658164, 3392291616, 0)]),
  ([], [])]

theorem low42_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 376, byValue 12⟩ .low 14 5 9 3 42 19 14 14 [(0, 14)] low42_3Hard low42_3Cuts 6 8 = true
  := by decide +kernel

theorem low42_3Table : hardAll false 42 0 low42_3Hard = true := by decide +kernel

theorem low42_3Codes : codes false 42 0 low42_3Cuts = true := by decide +kernel

def low42_4Hard : List Nat := []

def low42_4Cuts : Marks := [([], [(4488312, 3391538463, 14), (4529317, 3391503770, 11)]),
  ([], [(5195542, 3390969446, 2)])]

theorem low42_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 376, byValue 12⟩ .low 14 5 9 3 42 19 14 14 [(0, 14)] low42_4Hard low42_4Cuts 8 10 = true
  := by decide +kernel

theorem low42_4Table : hardAll false 42 0 low42_4Hard = true := by decide +kernel

theorem low42_4Codes : codes false 42 0 low42_4Cuts = true := by decide +kernel

def low42_5Hard : List Nat := []

def low42_5Cuts : Marks := [([], []),
  ([], [])]

theorem low42_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 376, byValue 12⟩ .low 14 5 9 3 42 19 14 14 [(0, 14)] low42_5Hard low42_5Cuts 10 12 = true
  := by decide +kernel

theorem low42_5Table : hardAll false 42 0 low42_5Hard = true := by decide +kernel

theorem low42_5Codes : codes false 42 0 low42_5Cuts = true := by decide +kernel

def low42_6Hard : List Nat := []

def low42_6Cuts : Marks := [([], []),
  ([], [])]

theorem low42_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 376, byValue 12⟩ .low 14 5 9 3 42 19 14 14 [(0, 14)] low42_6Hard low42_6Cuts 12 14 = true
  := by decide +kernel

theorem low42_6Table : hardAll false 42 0 low42_6Hard = true := by decide +kernel

theorem low42_6Codes : codes false 42 0 low42_6Cuts = true := by decide +kernel

def low42_7Hard : List Nat := []

def low42_7Cuts : Marks := [([], [(7355543, 3389548060, 31)]),
  ([], [])]

theorem low42_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 376, byValue 12⟩ .low 14 5 9 3 42 19 14 14 [(0, 14)] low42_7Hard low42_7Cuts 14 16 = true
  := by decide +kernel

theorem low42_7Table : hardAll false 42 0 low42_7Hard = true := by decide +kernel

theorem low42_7Codes : codes false 42 0 low42_7Cuts = true := by decide +kernel

def low43_0Hard : List Nat := []

def low43_0Cuts : Marks := [([], [(69461, 3388859855, 27), (114710, 3388771311, 24), (337341, 3388349038, 11)]),
  ([], [(683986, 3387732796, 22), (727648, 3387658500, 19), (847102, 3387458825, 12), (883789, 3387398533, 10), (1022491, 3387174837, 1)])]

theorem low43_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 375, byValue 12⟩ .low 14 5 9 3 43 19 14 14 [(0, 14)] low43_0Hard low43_0Cuts 0 2 = true
  := by decide +kernel

theorem low43_0Table : hardAll false 43 0 low43_0Hard = true := by decide +kernel

theorem low43_0Codes : codes false 43 0 low43_0Cuts = true := by decide +kernel

def low43_1Hard : List Nat := []

def low43_1Cuts : Marks := [([], []),
  ([], [(1621494, 3386279967, 29), (1983943, 3385788682, 6)])]

theorem low43_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 375, byValue 12⟩ .low 14 5 9 3 43 19 14 14 [(0, 14)] low43_1Hard low43_1Cuts 2 4 = true
  := by decide +kernel

theorem low43_1Table : hardAll false 43 0 low43_1Hard = true := by decide +kernel

theorem low43_1Codes : codes false 43 0 low43_1Cuts = true := by decide +kernel

def low43_2Hard : List Nat := []

def low43_2Cuts : Marks := [([], [(2456837, 3385197065, 10)]),
  ([], [])]

theorem low43_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 375, byValue 12⟩ .low 14 5 9 3 43 19 14 14 [(0, 14)] low43_2Hard low43_2Cuts 4 6 = true
  := by decide +kernel

theorem low43_2Table : hardAll false 43 0 low43_2Hard = true := by decide +kernel

theorem low43_2Codes : codes false 43 0 low43_2Cuts = true := by decide +kernel

def low43_3Hard : List Nat := []

def low43_3Cuts : Marks := [([], []),
  ([], [])]

theorem low43_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 375, byValue 12⟩ .low 14 5 9 3 43 19 14 14 [(0, 14)] low43_3Hard low43_3Cuts 6 8 = true
  := by decide +kernel

theorem low43_3Table : hardAll false 43 0 low43_3Hard = true := by decide +kernel

theorem low43_3Codes : codes false 43 0 low43_3Cuts = true := by decide +kernel

def low43_4Hard : List Nat := []

def low43_4Cuts : Marks := [([], [(4499424, 3383140435, 13), (4676003, 3382992842, 2)]),
  ([], [(4815495, 3382879039, 26)])]

theorem low43_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 375, byValue 12⟩ .low 14 5 9 3 43 19 14 14 [(0, 14)] low43_4Hard low43_4Cuts 8 10 = true
  := by decide +kernel

theorem low43_4Table : hardAll false 43 0 low43_4Hard = true := by decide +kernel

theorem low43_4Codes : codes false 43 0 low43_4Cuts = true := by decide +kernel

def low43_5Hard : List Nat := []

def low43_5Cuts : Marks := [([], [(5447586, 3382392112, 19), (5638403, 3382253740, 7)]),
  ([], [(5920954, 3382055627, 22)])]

theorem low43_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 375, byValue 12⟩ .low 14 5 9 3 43 19 14 14 [(0, 14)] low43_5Hard low43_5Cuts 10 12 = true
  := by decide +kernel

theorem low43_5Table : hardAll false 43 0 low43_5Hard = true := by decide +kernel

theorem low43_5Codes : codes false 43 0 low43_5Cuts = true := by decide +kernel

def low43_6Hard : List Nat := []

def low43_6Cuts : Marks := [([], [(6401360, 3381736160, 25)]),
  ([], [(6900415, 3381425553, 26)])]

theorem low43_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 375, byValue 12⟩ .low 14 5 9 3 43 19 14 14 [(0, 14)] low43_6Hard low43_6Cuts 12 14 = true
  := by decide +kernel

theorem low43_6Table : hardAll false 43 0 low43_6Hard = true := by decide +kernel

theorem low43_6Codes : codes false 43 0 low43_6Cuts = true := by decide +kernel

def low43_7Hard : List Nat := []

def low43_7Cuts : Marks := [([], []),
  ([], [])]

theorem low43_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 375, byValue 12⟩ .low 14 5 9 3 43 19 14 14 [(0, 14)] low43_7Hard low43_7Cuts 14 16 = true
  := by decide +kernel

theorem low43_7Table : hardAll false 43 0 low43_7Hard = true := by decide +kernel

theorem low43_7Codes : codes false 43 0 low43_7Cuts = true := by decide +kernel

def low44_0Hard : List Nat := []

def low44_0Cuts : Marks := [([], []),
  ([], [(933805, 3378928497, 7)])]

theorem low44_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 374, byValue 12⟩ .low 14 5 9 3 44 19 14 14 [(0, 14)] low44_0Hard low44_0Cuts 0 2 = true
  := by decide +kernel

theorem low44_0Table : hardAll false 44 0 low44_0Hard = true := by decide +kernel

theorem low44_0Codes : codes false 44 0 low44_0Cuts = true := by decide +kernel

def low44_1Hard : List Nat := []

def low44_1Cuts : Marks := [([], []),
  ([], [])]

theorem low44_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 374, byValue 12⟩ .low 14 5 9 3 44 19 14 14 [(0, 14)] low44_1Hard low44_1Cuts 2 4 = true
  := by decide +kernel

theorem low44_1Table : hardAll false 44 0 low44_1Hard = true := by decide +kernel

theorem low44_1Codes : codes false 44 0 low44_1Cuts = true := by decide +kernel

def low44_2Hard : List Nat := []

def low44_2Cuts : Marks := [([], []),
  ([], [])]

theorem low44_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 374, byValue 12⟩ .low 14 5 9 3 44 19 14 14 [(0, 14)] low44_2Hard low44_2Cuts 4 6 = true
  := by decide +kernel

theorem low44_2Table : hardAll false 44 0 low44_2Hard = true := by decide +kernel

theorem low44_2Codes : codes false 44 0 low44_2Cuts = true := by decide +kernel

def low44_3Hard : List Nat := []

def low44_3Cuts : Marks := [([], [(3323325, 3375848406, 21)]),
  ([], [])]

theorem low44_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 374, byValue 12⟩ .low 14 5 9 3 44 19 14 14 [(0, 14)] low44_3Hard low44_3Cuts 6 8 = true
  := by decide +kernel

theorem low44_3Table : hardAll false 44 0 low44_3Hard = true := by decide +kernel

theorem low44_3Codes : codes false 44 0 low44_3Cuts = true := by decide +kernel

def low44_4Hard : List Nat := [4210540]

def low44_4Cuts : Marks := [([], []),
  ([], [])]

theorem low44_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 374, byValue 12⟩ .low 14 5 9 3 44 19 14 14 [(0, 14)] low44_4Hard low44_4Cuts 8 10 = true
  := by decide +kernel

theorem low44_4Table : hardAll false 44 0 low44_4Hard = true := by decide +kernel

theorem low44_4Codes : codes false 44 0 low44_4Cuts = true := by decide +kernel

def low44_5Hard : List Nat := []

def low44_5Cuts : Marks := [([(16, .cols .cell .cell)], [(5536344, 3373938673, 14), (5546765, 3373931115, 13), (5597516, 3373894468, 10)]),
  ([], [(5830195, 3373729801, 28)])]

theorem low44_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 374, byValue 12⟩ .low 14 5 9 3 44 19 14 14 [(0, 13), (0, 14)] low44_5Hard low44_5Cuts 10
  12 = true := by decide +kernel

theorem low44_5Table : hardAll false 44 0 low44_5Hard = true := by decide +kernel

theorem low44_5Codes : codes false 44 0 low44_5Cuts = true := by decide +kernel

def low44_6Hard : List Nat := []

def low44_6Cuts : Marks := [([], []),
  ([], [])]

theorem low44_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 374, byValue 12⟩ .low 14 5 9 3 44 19 14 14 [(0, 14)] low44_6Hard low44_6Cuts 12 14 = true
  := by decide +kernel

theorem low44_6Table : hardAll false 44 0 low44_6Hard = true := by decide +kernel

theorem low44_6Codes : codes false 44 0 low44_6Cuts = true := by decide +kernel

def low44_7Hard : List Nat := []

def low44_7Cuts : Marks := [([], [(7623078, 3372621491, 14), (7853694, 3372496691, 0)]),
  ([], [])]

theorem low44_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 374, byValue 12⟩ .low 14 5 9 3 44 19 14 14 [(0, 14)] low44_7Hard low44_7Cuts 14 16 = true
  := by decide +kernel

theorem low44_7Table : hardAll false 44 0 low44_7Hard = true := by decide +kernel

theorem low44_7Codes : codes false 44 0 low44_7Cuts = true := by decide +kernel

def low45_0Hard : List Nat := []

def low45_0Cuts : Marks := [([], [(383554, 3371486868, 8)]),
  ([], [(589178, 3371119409, 28), (847031, 3370681741, 12), (892284, 3370607438, 9)])]

theorem low45_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 373, byValue 12⟩ .low 14 5 9 3 45 19 14 14 [(0, 14)] low45_0Hard low45_0Cuts 0 2 = true
  := by decide +kernel

theorem low45_0Table : hardAll false 45 0 low45_0Hard = true := by decide +kernel

theorem low45_0Codes : codes false 45 0 low45_0Cuts = true := by decide +kernel

def low45_1Hard : List Nat := []

def low45_1Cuts : Marks := [([], [(1370361, 3369864567, 12)]),
  ([], [])]

theorem low45_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 373, byValue 12⟩ .low 14 5 9 3 45 19 14 14 [(0, 14)] low45_1Hard low45_1Cuts 2 4 = true
  := by decide +kernel

theorem low45_1Table : hardAll false 45 0 low45_1Hard = true := by decide +kernel

theorem low45_1Codes : codes false 45 0 low45_1Cuts = true := by decide +kernel

def low45_2Hard : List Nat := []

def low45_2Cuts : Marks := [([], [(2353881, 3368544231, 16)]),
  ([], [])]

theorem low45_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 373, byValue 12⟩ .low 14 5 9 3 45 19 14 14 [(0, 14)] low45_2Hard low45_2Cuts 4 6 = true
  := by decide +kernel

theorem low45_2Table : hardAll false 45 0 low45_2Hard = true := by decide +kernel

theorem low45_2Codes : codes false 45 0 low45_2Cuts = true := by decide +kernel

def low45_3Hard : List Nat := []

def low45_3Cuts : Marks := [([], [(3480255, 3367300924, 11)]),
  ([], [(3823515, 3366967627, 22), (3878299, 3366916158, 19)])]

theorem low45_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 373, byValue 12⟩ .low 14 5 9 3 45 19 14 14 [(0, 14)] low45_3Hard low45_3Cuts 6 8 = true
  := by decide +kernel

theorem low45_3Table : hardAll false 45 0 low45_3Hard = true := by decide +kernel

theorem low45_3Codes : codes false 45 0 low45_3Cuts = true := by decide +kernel

def low45_4Hard : List Nat := []

def low45_4Cuts : Marks := [([], [(4211886, 3366612422, 30), (4432462, 3366420265, 17)]),
  ([(10, .cols .cell .cell)], [])]

theorem low45_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 373, byValue 12⟩ .low 14 5 9 3 45 19 14 14 [(0, 13), (0, 14)] low45_4Hard low45_4Cuts 8
  10 = true := by decide +kernel

theorem low45_4Table : hardAll false 45 0 low45_4Hard = true := by decide +kernel

theorem low45_4Codes : codes false 45 0 low45_4Cuts = true := by decide +kernel

def low45_5Hard : List Nat := []

def low45_5Cuts : Marks := [([], [(5336912, 3365696927, 26), (5558226, 3365534217, 12)]),
  ([], [])]

theorem low45_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 373, byValue 12⟩ .low 14 5 9 3 45 19 14 14 [(0, 14)] low45_5Hard low45_5Cuts 10 12 = true
  := by decide +kernel

theorem low45_5Table : hardAll false 45 0 low45_5Hard = true := by decide +kernel

theorem low45_5Codes : codes false 45 0 low45_5Cuts = true := by decide +kernel

def low45_6Hard : List Nat := []

def low45_6Cuts : Marks := [([], []),
  ([], [(7050322, 3364558973, 17)])]

theorem low45_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 373, byValue 12⟩ .low 14 5 9 3 45 19 14 14 [(0, 14)] low45_6Hard low45_6Cuts 12 14 = true
  := by decide +kernel

theorem low45_6Table : hardAll false 45 0 low45_6Hard = true := by decide +kernel

theorem low45_6Codes : codes false 45 0 low45_6Cuts = true := by decide +kernel

def low45_7Hard : List Nat := []

def low45_7Cuts : Marks := [([], []),
  ([], [])]

theorem low45_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 373, byValue 12⟩ .low 14 5 9 3 45 19 14 14 [(0, 14)] low45_7Hard low45_7Cuts 14 16 = true
  := by decide +kernel

theorem low45_7Table : hardAll false 45 0 low45_7Hard = true := by decide +kernel

theorem low45_7Codes : codes false 45 0 low45_7Cuts = true := by decide +kernel

def low46_0Hard : List Nat := []

def low46_0Cuts : Marks := [([], [(292437, 3363266674, 14)]),
  ([], [])]

theorem low46_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 372, byValue 12⟩ .low 14 5 9 3 46 19 14 14 [(0, 14)] low46_0Hard low46_0Cuts 0 2 = true
  := by decide +kernel

theorem low46_0Table : hardAll false 46 0 low46_0Hard = true := by decide +kernel

theorem low46_0Codes : codes false 46 0 low46_0Cuts = true := by decide +kernel

def low46_1Hard : List Nat := []

def low46_1Cuts : Marks := [([], [(1530463, 3361243204, 2)]),
  ([], [])]

theorem low46_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 372, byValue 12⟩ .low 14 5 9 3 46 19 14 14 [(0, 14)] low46_1Hard low46_1Cuts 2 4 = true
  := by decide +kernel

theorem low46_1Table : hardAll false 46 0 low46_1Hard = true := by decide +kernel

theorem low46_1Codes : codes false 46 0 low46_1Cuts = true := by decide +kernel

def low46_2Hard : List Nat := []

def low46_2Cuts : Marks := [([], [(2121500, 3360445308, 30)]),
  ([], [])]

theorem low46_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 372, byValue 12⟩ .low 14 5 9 3 46 19 14 14 [(0, 14)] low46_2Hard low46_2Cuts 4 6 = true
  := by decide +kernel

theorem low46_2Table : hardAll false 46 0 low46_2Hard = true := by decide +kernel

theorem low46_2Codes : codes false 46 0 low46_2Cuts = true := by decide +kernel

def low46_3Hard : List Nat := []

def low46_3Cuts : Marks := [([], [(3194598, 3359204761, 29)]),
  ([], [])]

theorem low46_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 372, byValue 12⟩ .low 14 5 9 3 46 19 14 14 [(0, 14)] low46_3Hard low46_3Cuts 6 8 = true
  := by decide +kernel

theorem low46_3Table : hardAll false 46 0 low46_3Hard = true := by decide +kernel

theorem low46_3Codes : codes false 46 0 low46_3Cuts = true := by decide +kernel

def low46_4Hard : List Nat := []

def low46_4Cuts : Marks := [([], [(4221378, 3358215425, 30)]),
  ([], [])]

theorem low46_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 372, byValue 12⟩ .low 14 5 9 3 46 19 14 14 [(0, 14)] low46_4Hard low46_4Cuts 8 10 = true
  := by decide +kernel

theorem low46_4Table : hardAll false 46 0 low46_4Hard = true := by decide +kernel

theorem low46_4Codes : codes false 46 0 low46_4Cuts = true := by decide +kernel

def low46_5Hard : List Nat := []

def low46_5Cuts : Marks := [([], [(5245932, 3357376759, 31)]),
  ([], [])]

theorem low46_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 372, byValue 12⟩ .low 14 5 9 3 46 19 14 14 [(0, 14)] low46_5Hard low46_5Cuts 10 12 = true
  := by decide +kernel

theorem low46_5Table : hardAll false 46 0 low46_5Hard = true := by decide +kernel

theorem low46_5Codes : codes false 46 0 low46_5Cuts = true := by decide +kernel

def low46_6Hard : List Nat := [6610533]

def low46_6Cuts : Marks := [([], [(6402803, 3356569441, 25), (6624466, 3356428958, 11)]),
  ([], [(7257469, 3356049695, 5)])]

theorem low46_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 372, byValue 12⟩ .low 14 5 9 3 46 19 14 14 [(0, 14)] low46_6Hard low46_6Cuts 12 14 = true
  := by decide +kernel

theorem low46_6Table : hardAll false 46 0 low46_6Hard = true := by decide +kernel

theorem low46_6Codes : codes false 46 0 low46_6Cuts = true := by decide +kernel

def low46_7Hard : List Nat := []

def low46_7Cuts : Marks := [([], [(7615412, 3355848513, 15)]),
  ([], [])]

theorem low46_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 372, byValue 12⟩ .low 14 5 9 3 46 19 14 14 [(0, 14)] low46_7Hard low46_7Cuts 14 16 = true
  := by decide +kernel

theorem low46_7Table : hardAll false 46 0 low46_7Hard = true := by decide +kernel

theorem low46_7Codes : codes false 46 0 low46_7Cuts = true := by decide +kernel

def low47_0Hard : List Nat := []

def low47_0Cuts : Marks := [([], [(193073, 3355065816, 20), (466387, 3354559628, 3), (470064, 3354553032, 3)]),
  ([], [])]

theorem low47_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 371, byValue 12⟩ .low 14 5 9 3 47 19 14 14 [(0, 14)] low47_0Hard low47_0Cuts 0 2 = true
  := by decide +kernel

theorem low47_0Table : hardAll false 47 0 low47_0Hard = true := by decide +kernel

theorem low47_0Codes : codes false 47 0 low47_0Cuts = true := by decide +kernel

def low47_1Hard : List Nat := []

def low47_1Cuts : Marks := [([], [(1105266, 3353490089, 28), (1475883, 3352933138, 5)]),
  ([], [(1623736, 3352722456, 28), (2081203, 3352108277, 0)])]

theorem low47_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 371, byValue 12⟩ .low 14 5 9 3 47 19 14 14 [(0, 14)] low47_1Hard low47_1Cuts 2 4 = true
  := by decide +kernel

theorem low47_1Table : hardAll false 47 0 low47_1Hard = true := by decide +kernel

theorem low47_1Codes : codes false 47 0 low47_1Cuts = true := by decide +kernel

def low47_2Hard : List Nat := []

def low47_2Cuts : Marks := [([], []),
  ([], [(2808109, 3351235589, 20), (2819071, 3351223295, 19)])]

theorem low47_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 371, byValue 12⟩ .low 14 5 9 3 47 19 14 14 [(0, 14)] low47_2Hard low47_2Cuts 4 6 = true
  := by decide +kernel

theorem low47_2Table : hardAll false 47 0 low47_2Hard = true := by decide +kernel

theorem low47_2Codes : codes false 47 0 low47_2Cuts = true := by decide +kernel

def low47_3Hard : List Nat := []

def low47_3Cuts : Marks := [([], [(3372239, 3350632669, 18)]),
  ([], [(4058568, 3349972839, 8)])]

theorem low47_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 371, byValue 12⟩ .low 14 5 9 3 47 19 14 14 [(0, 14)] low47_3Hard low47_3Cuts 6 8 = true
  := by decide +kernel

theorem low47_3Table : hardAll false 47 0 low47_3Hard = true := by decide +kernel

theorem low47_3Codes : codes false 47 0 low47_3Cuts = true := by decide +kernel

def low47_4Hard : List Nat := []

def low47_4Cuts : Marks := [([], []),
  ([], [])]

theorem low47_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 371, byValue 12⟩ .low 14 5 9 3 47 19 14 14 [(0, 14)] low47_4Hard low47_4Cuts 8 10 = true
  := by decide +kernel

theorem low47_4Table : hardAll false 47 0 low47_4Hard = true := by decide +kernel

theorem low47_4Codes : codes false 47 0 low47_4Cuts = true := by decide +kernel

def low47_5Hard : List Nat := []

def low47_5Cuts : Marks := [([], []),
  ([], [])]

theorem low47_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 371, byValue 12⟩ .low 14 5 9 3 47 19 14 14 [(0, 14)] low47_5Hard low47_5Cuts 10 12 = true
  := by decide +kernel

theorem low47_5Table : hardAll false 47 0 low47_5Hard = true := by decide +kernel

theorem low47_5Codes : codes false 47 0 low47_5Cuts = true := by decide +kernel

def low47_6Hard : List Nat := []

def low47_6Cuts : Marks := [([], []),
  ([], [])]

theorem low47_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 371, byValue 12⟩ .low 14 5 9 3 47 19 14 14 [(0, 14)] low47_6Hard low47_6Cuts 12 14 = true
  := by decide +kernel

theorem low47_6Table : hardAll false 47 0 low47_6Hard = true := by decide +kernel

theorem low47_6Codes : codes false 47 0 low47_6Cuts = true := by decide +kernel

def low47_7Hard : List Nat := []

def low47_7Cuts : Marks := [([], []),
  ([], [(8005362, 3347250769, 23)])]

theorem low47_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 371, byValue 12⟩ .low 14 5 9 3 47 19 14 14 [(0, 14)] low47_7Hard low47_7Cuts 14 16 = true
  := by decide +kernel

theorem low47_7Table : hardAll false 47 0 low47_7Hard = true := by decide +kernel

theorem low47_7Codes : codes false 47 0 low47_7Cuts = true := by decide +kernel

def low48_0Hard : List Nat := []

def low48_0Cuts : Marks := [([], [(488898, 3346130793, 2)]),
  ([], [])]

theorem low48_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 370, byValue 12⟩ .low 14 5 9 3 48 19 14 14 [(0, 14)] low48_0Hard low48_0Cuts 0 2 = true
  := by decide +kernel

theorem low48_0Table : hardAll false 48 0 low48_0Hard = true := by decide +kernel

theorem low48_0Codes : codes false 48 0 low48_0Cuts = true := by decide +kernel

def low48_1Hard : List Nat := []

def low48_1Cuts : Marks := [([], []),
  ([], [(1634561, 3344318740, 28)])]

theorem low48_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 370, byValue 12⟩ .low 14 5 9 3 48 19 14 14 [(0, 14)] low48_1Hard low48_1Cuts 2 4 = true
  := by decide +kernel

theorem low48_1Table : hardAll false 48 0 low48_1Hard = true := by decide +kernel

theorem low48_1Codes : codes false 48 0 low48_1Cuts = true := by decide +kernel

end AsIf.Digamma
