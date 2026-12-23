import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades low21, low22, low23, low24, low25, low26, low27, low28, low29, low30. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def low21_4Hard : List Nat := []

def low21_4Cuts : Marks := [([], []),
  ([], [])]

theorem low21_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 397, byValue 12⟩ .low 14 5 9 3 21 19 14 14 [(0, 14)] low21_4Hard low21_4Cuts 8 10 = true
  := by decide +kernel

theorem low21_4Table : tinyAll false 21 low21_4Hard = true := by decide +kernel

def low21_5Hard : List Nat := []

def low21_5Cuts : Marks := [([], []),
  ([], [])]

theorem low21_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 397, byValue 12⟩ .low 14 5 9 3 21 19 14 14 [(0, 14)] low21_5Hard low21_5Cuts 10 12 = true
  := by decide +kernel

theorem low21_5Table : tinyAll false 21 low21_5Hard = true := by decide +kernel

def low21_6Hard : List Nat := []

def low21_6Cuts : Marks := [([], []),
  ([], [])]

theorem low21_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 397, byValue 12⟩ .low 14 5 9 3 21 19 14 14 [(0, 14)] low21_6Hard low21_6Cuts 12 14 = true
  := by decide +kernel

theorem low21_6Table : tinyAll false 21 low21_6Hard = true := by decide +kernel

def low21_7Hard : List Nat := [7441411, 8151778, 8166199]

def low21_7Cuts : Marks := [([], []),
  ([], [])]

theorem low21_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 397, byValue 12⟩ .low 14 5 9 3 21 19 14 14 [(0, 14)] low21_7Hard low21_7Cuts 14 16 = true
  := by decide +kernel

theorem low21_7Table : tinyAll false 21 low21_7Hard = true := by decide +kernel

def low22_0Hard : List Nat := [63110, 263189, 328079, 430223, 487911, 608463, 610297, 714993]

def low22_0Cuts : Marks := [([], []),
  ([], [])]

theorem low22_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 396, byValue 12⟩ .low 14 5 9 3 22 19 14 14 [(0, 14)] low22_0Hard low22_0Cuts 0 2 = true
  := by decide +kernel

theorem low22_0Table : tinyAll false 22 low22_0Hard = true := by decide +kernel

def low22_1Hard : List Nat := [2039785]

def low22_1Cuts : Marks := [([], []),
  ([], [])]

theorem low22_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 396, byValue 12⟩ .low 14 5 9 3 22 19 14 14 [(0, 14)] low22_1Hard low22_1Cuts 2 4 = true
  := by decide +kernel

theorem low22_1Table : tinyAll false 22 low22_1Hard = true := by decide +kernel

def low22_2Hard : List Nat := [2181413, 2455959]

def low22_2Cuts : Marks := [([], []),
  ([], [])]

theorem low22_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 396, byValue 12⟩ .low 14 5 9 3 22 19 14 14 [(0, 14)] low22_2Hard low22_2Cuts 4 6 = true
  := by decide +kernel

theorem low22_2Table : tinyAll false 22 low22_2Hard = true := by decide +kernel

def low22_3Hard : List Nat := [3632960]

def low22_3Cuts : Marks := [([], []),
  ([], [])]

theorem low22_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 396, byValue 12⟩ .low 14 5 9 3 22 19 14 14 [(0, 14)] low22_3Hard low22_3Cuts 6 8 = true
  := by decide +kernel

theorem low22_3Table : tinyAll false 22 low22_3Hard = true := by decide +kernel

def low22_4Hard : List Nat := [4479959, 4495525, 4872512]

def low22_4Cuts : Marks := [([], []),
  ([], [])]

theorem low22_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 396, byValue 12⟩ .low 14 5 9 3 22 19 14 14 [(0, 14)] low22_4Hard low22_4Cuts 8 10 = true
  := by decide +kernel

theorem low22_4Table : tinyAll false 22 low22_4Hard = true := by decide +kernel

def low22_5Hard : List Nat := [5243712, 5980478]

def low22_5Cuts : Marks := [([], []),
  ([], [])]

theorem low22_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 396, byValue 12⟩ .low 14 5 9 3 22 19 14 14 [(0, 14)] low22_5Hard low22_5Cuts 10 12 = true
  := by decide +kernel

theorem low22_5Table : tinyAll false 22 low22_5Hard = true := by decide +kernel

def low22_6Hard : List Nat := []

def low22_6Cuts : Marks := [([], []),
  ([(9, .cols .cell .cell)], [])]

theorem low22_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 396, byValue 12⟩ .low 14 5 9 3 22 19 14 14 [(0, 13), (0, 14)] low22_6Hard low22_6Cuts 12
  14 = true := by decide +kernel

theorem low22_6Table : tinyAll false 22 low22_6Hard = true := by decide +kernel

def low22_7Hard : List Nat := [7747118]

def low22_7Cuts : Marks := [([], []),
  ([(1, .cols .cell .cell)], [])]

theorem low22_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 396, byValue 12⟩ .low 14 5 9 3 22 19 14 14 [(0, 13), (0, 14)] low22_7Hard low22_7Cuts 14
  16 = true := by decide +kernel

theorem low22_7Table : tinyAll false 22 low22_7Hard = true := by decide +kernel

def low23_0Hard : List Nat := [596360, 610297, 759359]

def low23_0Cuts : Marks := [([(32, .cols .cell .cell)], []),
  ([], [])]

theorem low23_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 395, byValue 12⟩ .low 14 5 9 3 23 19 14 14 [(0, 13), (0, 14)] low23_0Hard low23_0Cuts 0 2
  = true := by decide +kernel

theorem low23_0Table : tinyAll false 23 low23_0Hard = true := by decide +kernel

def low23_1Hard : List Nat := [1604851, 1751032]

def low23_1Cuts : Marks := [([], []),
  ([], [])]

theorem low23_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 395, byValue 12⟩ .low 14 5 9 3 23 19 14 14 [(0, 14)] low23_1Hard low23_1Cuts 2 4 = true
  := by decide +kernel

theorem low23_1Table : tinyAll false 23 low23_1Hard = true := by decide +kernel

def low23_2Hard : List Nat := [2688453]

def low23_2Cuts : Marks := [([], []),
  ([], [])]

theorem low23_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 395, byValue 12⟩ .low 14 5 9 3 23 19 14 14 [(0, 14)] low23_2Hard low23_2Cuts 4 6 = true
  := by decide +kernel

theorem low23_2Table : tinyAll false 23 low23_2Hard = true := by decide +kernel

def low23_3Hard : List Nat := []

def low23_3Cuts : Marks := [([], []),
  ([], [])]

theorem low23_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 395, byValue 12⟩ .low 14 5 9 3 23 19 14 14 [(0, 14)] low23_3Hard low23_3Cuts 6 8 = true
  := by decide +kernel

theorem low23_3Table : tinyAll false 23 low23_3Hard = true := by decide +kernel

def low23_4Hard : List Nat := []

def low23_4Cuts : Marks := [([], []),
  ([], [])]

theorem low23_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 395, byValue 12⟩ .low 14 5 9 3 23 19 14 14 [(0, 14)] low23_4Hard low23_4Cuts 8 10 = true
  := by decide +kernel

theorem low23_4Table : tinyAll false 23 low23_4Hard = true := by decide +kernel

def low23_5Hard : List Nat := []

def low23_5Cuts : Marks := [([], []),
  ([], [])]

theorem low23_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 395, byValue 12⟩ .low 14 5 9 3 23 19 14 14 [(0, 14)] low23_5Hard low23_5Cuts 10 12 = true
  := by decide +kernel

theorem low23_5Table : tinyAll false 23 low23_5Hard = true := by decide +kernel

def low23_6Hard : List Nat := [7105683, 7146143, 7305803]

def low23_6Cuts : Marks := [([], []),
  ([], [])]

theorem low23_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 395, byValue 12⟩ .low 14 5 9 3 23 19 14 14 [(0, 14)] low23_6Hard low23_6Cuts 12 14 = true
  := by decide +kernel

theorem low23_6Table : tinyAll false 23 low23_6Hard = true := by decide +kernel

def low23_7Hard : List Nat := [8182801]

def low23_7Cuts : Marks := [([], []),
  ([], [])]

theorem low23_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 395, byValue 12⟩ .low 14 5 9 3 23 19 14 14 [(0, 14)] low23_7Hard low23_7Cuts 14 16 = true
  := by decide +kernel

theorem low23_7Table : tinyAll false 23 low23_7Hard = true := by decide +kernel

def low24_0Hard : List Nat := [298913, 795412]

def low24_0Cuts : Marks := [([], []),
  ([], [])]

theorem low24_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 394, byValue 12⟩ .low 14 5 9 3 24 19 14 14 [(0, 14)] low24_0Hard low24_0Cuts 0 2 = true
  := by decide +kernel

theorem low24_0Table : tinyAll false 24 low24_0Hard = true := by decide +kernel

def low24_1Hard : List Nat := [1235703, 1360141, 1520398]

def low24_1Cuts : Marks := [([], []),
  ([], [])]

theorem low24_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 394, byValue 12⟩ .low 14 5 9 3 24 19 14 14 [(0, 14)] low24_1Hard low24_1Cuts 2 4 = true
  := by decide +kernel

theorem low24_1Table : tinyAll false 24 low24_1Hard = true := by decide +kernel

def low24_2Hard : List Nat := [2762846, 2880125, 2973782]

def low24_2Cuts : Marks := [([(11, .cols .cell .cell)], []),
  ([], [])]

theorem low24_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 394, byValue 12⟩ .low 14 5 9 3 24 19 14 14 [(0, 13), (0, 14)] low24_2Hard low24_2Cuts 4 6
  = true := by decide +kernel

theorem low24_2Table : tinyAll false 24 low24_2Hard = true := by decide +kernel

def low24_3Hard : List Nat := [3267981, 3657279]

def low24_3Cuts : Marks := [([], []),
  ([], [])]

theorem low24_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 394, byValue 12⟩ .low 14 5 9 3 24 19 14 14 [(0, 14)] low24_3Hard low24_3Cuts 6 8 = true
  := by decide +kernel

theorem low24_3Table : tinyAll false 24 low24_3Hard = true := by decide +kernel

def low24_4Hard : List Nat := []

def low24_4Cuts : Marks := [([], []),
  ([], [])]

theorem low24_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 394, byValue 12⟩ .low 14 5 9 3 24 19 14 14 [(0, 14)] low24_4Hard low24_4Cuts 8 10 = true
  := by decide +kernel

theorem low24_4Table : tinyAll false 24 low24_4Hard = true := by decide +kernel

def low24_5Hard : List Nat := []

def low24_5Cuts : Marks := [([], []),
  ([], [])]

theorem low24_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 394, byValue 12⟩ .low 14 5 9 3 24 19 14 14 [(0, 14)] low24_5Hard low24_5Cuts 10 12 = true
  := by decide +kernel

theorem low24_5Table : tinyAll false 24 low24_5Hard = true := by decide +kernel

def low24_6Hard : List Nat := [6698908, 7100811]

def low24_6Cuts : Marks := [([], []),
  ([], [])]

theorem low24_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 394, byValue 12⟩ .low 14 5 9 3 24 19 14 14 [(0, 14)] low24_6Hard low24_6Cuts 12 14 = true
  := by decide +kernel

theorem low24_6Table : tinyAll false 24 low24_6Hard = true := by decide +kernel

def low24_7Hard : List Nat := []

def low24_7Cuts : Marks := [([], []),
  ([], [])]

theorem low24_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 394, byValue 12⟩ .low 14 5 9 3 24 19 14 14 [(0, 14)] low24_7Hard low24_7Cuts 14 16 = true
  := by decide +kernel

theorem low24_7Table : tinyAll false 24 low24_7Hard = true := by decide +kernel

def low25_0Hard : List Nat := [319768, 502458, 527896]

def low25_0Cuts : Marks := [([], []),
  ([], [])]

theorem low25_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 393, byValue 12⟩ .low 14 5 9 3 25 19 14 14 [(0, 14)] low25_0Hard low25_0Cuts 0 2 = true
  := by decide +kernel

theorem low25_0Table : tinyAll false 25 low25_0Hard = true := by decide +kernel

def low25_1Hard : List Nat := [1087270, 1366860, 1812125]

def low25_1Cuts : Marks := [([], []),
  ([], [])]

theorem low25_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 393, byValue 12⟩ .low 14 5 9 3 25 19 14 14 [(0, 14)] low25_1Hard low25_1Cuts 2 4 = true
  := by decide +kernel

theorem low25_1Table : tinyAll false 25 low25_1Hard = true := by decide +kernel

def low25_2Hard : List Nat := [2597585]

def low25_2Cuts : Marks := [([], []),
  ([], [])]

theorem low25_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 393, byValue 12⟩ .low 14 5 9 3 25 19 14 14 [(0, 14)] low25_2Hard low25_2Cuts 4 6 = true
  := by decide +kernel

theorem low25_2Table : tinyAll false 25 low25_2Hard = true := by decide +kernel

def low25_3Hard : List Nat := [3675290]

def low25_3Cuts : Marks := [([], []),
  ([], [])]

theorem low25_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 393, byValue 12⟩ .low 14 5 9 3 25 19 14 14 [(0, 14)] low25_3Hard low25_3Cuts 6 8 = true
  := by decide +kernel

theorem low25_3Table : tinyAll false 25 low25_3Hard = true := by decide +kernel

def low25_4Hard : List Nat := [4391164]

def low25_4Cuts : Marks := [([], []),
  ([], [])]

theorem low25_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 393, byValue 12⟩ .low 14 5 9 3 25 19 14 14 [(0, 14)] low25_4Hard low25_4Cuts 8 10 = true
  := by decide +kernel

theorem low25_4Table : tinyAll false 25 low25_4Hard = true := by decide +kernel

def low25_5Hard : List Nat := []

def low25_5Cuts : Marks := [([], []),
  ([], [])]

theorem low25_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 393, byValue 12⟩ .low 14 5 9 3 25 19 14 14 [(0, 14)] low25_5Hard low25_5Cuts 10 12 = true
  := by decide +kernel

theorem low25_5Table : tinyAll false 25 low25_5Hard = true := by decide +kernel

def low25_6Hard : List Nat := []

def low25_6Cuts : Marks := [([], []),
  ([], [])]

theorem low25_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 393, byValue 12⟩ .low 14 5 9 3 25 19 14 14 [(0, 14)] low25_6Hard low25_6Cuts 12 14 = true
  := by decide +kernel

theorem low25_6Table : tinyAll false 25 low25_6Hard = true := by decide +kernel

def low25_7Hard : List Nat := [7982183]

def low25_7Cuts : Marks := [([], []),
  ([], [])]

theorem low25_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 393, byValue 12⟩ .low 14 5 9 3 25 19 14 14 [(0, 14)] low25_7Hard low25_7Cuts 14 16 = true
  := by decide +kernel

theorem low25_7Table : tinyAll false 25 low25_7Hard = true := by decide +kernel

def low26_0Hard : List Nat := [260977, 389119, 652533, 942210]

def low26_0Cuts : Marks := [([], []),
  ([], [])]

theorem low26_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 392, byValue 12⟩ .low 14 5 9 3 26 19 14 14 [(0, 14)] low26_0Hard low26_0Cuts 0 2 = true
  := by decide +kernel

theorem low26_0Table : tinyAll false 26 low26_0Hard = true := by decide +kernel

def low26_1Hard : List Nat := [1353175, 1650006, 1880107]

def low26_1Cuts : Marks := [([], []),
  ([], [])]

theorem low26_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 392, byValue 12⟩ .low 14 5 9 3 26 19 14 14 [(0, 14)] low26_1Hard low26_1Cuts 2 4 = true
  := by decide +kernel

theorem low26_1Table : tinyAll false 26 low26_1Hard = true := by decide +kernel

def low26_2Hard : List Nat := [2343698, 2920071]

def low26_2Cuts : Marks := [([], []),
  ([], [])]

theorem low26_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 392, byValue 12⟩ .low 14 5 9 3 26 19 14 14 [(0, 14)] low26_2Hard low26_2Cuts 4 6 = true
  := by decide +kernel

theorem low26_2Table : tinyAll false 26 low26_2Hard = true := by decide +kernel

def low26_3Hard : List Nat := [3574085]

def low26_3Cuts : Marks := [([], []),
  ([], [])]

theorem low26_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 392, byValue 12⟩ .low 14 5 9 3 26 19 14 14 [(0, 14)] low26_3Hard low26_3Cuts 6 8 = true
  := by decide +kernel

theorem low26_3Table : tinyAll false 26 low26_3Hard = true := by decide +kernel

def low26_4Hard : List Nat := []

def low26_4Cuts : Marks := [([], []),
  ([], [])]

theorem low26_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 392, byValue 12⟩ .low 14 5 9 3 26 19 14 14 [(0, 14)] low26_4Hard low26_4Cuts 8 10 = true
  := by decide +kernel

theorem low26_4Table : tinyAll false 26 low26_4Hard = true := by decide +kernel

def low26_5Hard : List Nat := [6105740]

def low26_5Cuts : Marks := [([], []),
  ([], [])]

theorem low26_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 392, byValue 12⟩ .low 14 5 9 3 26 19 14 14 [(0, 14)] low26_5Hard low26_5Cuts 10 12 = true
  := by decide +kernel

theorem low26_5Table : tinyAll false 26 low26_5Hard = true := by decide +kernel

def low26_6Hard : List Nat := [7184676]

def low26_6Cuts : Marks := [([], []),
  ([], [])]

theorem low26_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 392, byValue 12⟩ .low 14 5 9 3 26 19 14 14 [(0, 14)] low26_6Hard low26_6Cuts 12 14 = true
  := by decide +kernel

theorem low26_6Table : tinyAll false 26 low26_6Hard = true := by decide +kernel

def low26_7Hard : List Nat := [8211667]

def low26_7Cuts : Marks := [([], []),
  ([], [])]

theorem low26_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 392, byValue 12⟩ .low 14 5 9 3 26 19 14 14 [(0, 14)] low26_7Hard low26_7Cuts 14 16 = true
  := by decide +kernel

theorem low26_7Table : tinyAll false 26 low26_7Hard = true := by decide +kernel

def low27_0Hard : List Nat := []

def low27_0Cuts : Marks := [([], []),
  ([], [])]

theorem low27_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 391, byValue 12⟩ .low 14 5 9 3 27 19 14 14 [(0, 14)] low27_0Hard low27_0Cuts 0 2 = true
  := by decide +kernel

theorem low27_0Table : tinyAll false 27 low27_0Hard = true := by decide +kernel

def low27_1Hard : List Nat := [1083279, 1138986, 1236377, 1728370, 1945448, 1987624]

def low27_1Cuts : Marks := [([], []),
  ([], [])]

theorem low27_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 391, byValue 12⟩ .low 14 5 9 3 27 19 14 14 [(0, 14)] low27_1Hard low27_1Cuts 2 4 = true
  := by decide +kernel

theorem low27_1Table : tinyAll false 27 low27_1Hard = true := by decide +kernel

def low27_2Hard : List Nat := [2178206]

def low27_2Cuts : Marks := [([], []),
  ([], [])]

theorem low27_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 391, byValue 12⟩ .low 14 5 9 3 27 19 14 14 [(0, 14)] low27_2Hard low27_2Cuts 4 6 = true
  := by decide +kernel

theorem low27_2Table : tinyAll false 27 low27_2Hard = true := by decide +kernel

def low27_3Hard : List Nat := [3160238]

def low27_3Cuts : Marks := [([], []),
  ([], [])]

theorem low27_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 391, byValue 12⟩ .low 14 5 9 3 27 19 14 14 [(0, 14)] low27_3Hard low27_3Cuts 6 8 = true
  := by decide +kernel

theorem low27_3Table : tinyAll false 27 low27_3Hard = true := by decide +kernel

def low27_4Hard : List Nat := []

def low27_4Cuts : Marks := [([], []),
  ([], [])]

theorem low27_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 391, byValue 12⟩ .low 14 5 9 3 27 19 14 14 [(0, 14)] low27_4Hard low27_4Cuts 8 10 = true
  := by decide +kernel

theorem low27_4Table : tinyAll false 27 low27_4Hard = true := by decide +kernel

def low27_5Hard : List Nat := []

def low27_5Cuts : Marks := [([], []),
  ([], [])]

theorem low27_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 391, byValue 12⟩ .low 14 5 9 3 27 19 14 14 [(0, 14)] low27_5Hard low27_5Cuts 10 12 = true
  := by decide +kernel

theorem low27_5Table : tinyAll false 27 low27_5Hard = true := by decide +kernel

def low27_6Hard : List Nat := [7250061]

def low27_6Cuts : Marks := [([], []),
  ([], [])]

theorem low27_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 391, byValue 12⟩ .low 14 5 9 3 27 19 14 14 [(0, 14)] low27_6Hard low27_6Cuts 12 14 = true
  := by decide +kernel

theorem low27_6Table : tinyAll false 27 low27_6Hard = true := by decide +kernel

def low27_7Hard : List Nat := [8303592]

def low27_7Cuts : Marks := [([], []),
  ([], [])]

theorem low27_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 391, byValue 12⟩ .low 14 5 9 3 27 19 14 14 [(0, 14)] low27_7Hard low27_7Cuts 14 16 = true
  := by decide +kernel

theorem low27_7Table : tinyAll false 27 low27_7Hard = true := by decide +kernel

def low28_0Hard : List Nat := [798325]

def low28_0Cuts : Marks := [([], []),
  ([], [])]

theorem low28_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 390, byValue 12⟩ .low 14 5 9 3 28 19 14 14 [(0, 14)] low28_0Hard low28_0Cuts 0 2 = true
  := by decide +kernel

theorem low28_0Table : tinyAll false 28 low28_0Hard = true := by decide +kernel

def low28_1Hard : List Nat := [1349407, 2071966]

def low28_1Cuts : Marks := [([], []),
  ([], [])]

theorem low28_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 390, byValue 12⟩ .low 14 5 9 3 28 19 14 14 [(0, 14)] low28_1Hard low28_1Cuts 2 4 = true
  := by decide +kernel

theorem low28_1Table : tinyAll false 28 low28_1Hard = true := by decide +kernel

def low28_2Hard : List Nat := [2940548]

def low28_2Cuts : Marks := [([], []),
  ([], [])]

theorem low28_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 390, byValue 12⟩ .low 14 5 9 3 28 19 14 14 [(0, 14)] low28_2Hard low28_2Cuts 4 6 = true
  := by decide +kernel

theorem low28_2Table : tinyAll false 28 low28_2Hard = true := by decide +kernel

def low28_3Hard : List Nat := [3640542, 3672942]

def low28_3Cuts : Marks := [([], []),
  ([], [])]

theorem low28_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 390, byValue 12⟩ .low 14 5 9 3 28 19 14 14 [(0, 14)] low28_3Hard low28_3Cuts 6 8 = true
  := by decide +kernel

theorem low28_3Table : tinyAll false 28 low28_3Hard = true := by decide +kernel

def low28_4Hard : List Nat := []

def low28_4Cuts : Marks := [([], []),
  ([], [])]

theorem low28_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 390, byValue 12⟩ .low 14 5 9 3 28 19 14 14 [(0, 14)] low28_4Hard low28_4Cuts 8 10 = true
  := by decide +kernel

theorem low28_4Table : tinyAll false 28 low28_4Hard = true := by decide +kernel

def low28_5Hard : List Nat := [5806852, 6202329]

def low28_5Cuts : Marks := [([], []),
  ([], [])]

theorem low28_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 390, byValue 12⟩ .low 14 5 9 3 28 19 14 14 [(0, 14)] low28_5Hard low28_5Cuts 10 12 = true
  := by decide +kernel

theorem low28_5Table : tinyAll false 28 low28_5Hard = true := by decide +kernel

def low28_6Hard : List Nat := [6446461, 6888070, 7316099]

def low28_6Cuts : Marks := [([], []),
  ([], [])]

theorem low28_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 390, byValue 12⟩ .low 14 5 9 3 28 19 14 14 [(0, 14)] low28_6Hard low28_6Cuts 12 14 = true
  := by decide +kernel

theorem low28_6Table : tinyAll false 28 low28_6Hard = true := by decide +kernel

def low28_7Hard : List Nat := []

def low28_7Cuts : Marks := [([], []),
  ([], [])]

theorem low28_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 390, byValue 12⟩ .low 14 5 9 3 28 19 14 14 [(0, 14)] low28_7Hard low28_7Cuts 14 16 = true
  := by decide +kernel

theorem low28_7Table : tinyAll false 28 low28_7Hard = true := by decide +kernel

def low29_0Hard : List Nat := [957702]

def low29_0Cuts : Marks := [([(31, .cell)], []),
  ([], [])]

theorem low29_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 389, byValue 12⟩ .low 14 5 9 3 29 19 14 14 [(0, 14)] low29_0Hard low29_0Cuts 0 2 = true
  := by decide +kernel

theorem low29_0Table : tinyAll false 29 low29_0Hard = true := by decide +kernel

def low29_1Hard : List Nat := []

def low29_1Cuts : Marks := [([], []),
  ([], [])]

theorem low29_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 389, byValue 12⟩ .low 14 5 9 3 29 19 14 14 [(0, 14)] low29_1Hard low29_1Cuts 2 4 = true
  := by decide +kernel

theorem low29_1Table : tinyAll false 29 low29_1Hard = true := by decide +kernel

def low29_2Hard : List Nat := []

def low29_2Cuts : Marks := [([], []),
  ([], [])]

theorem low29_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 389, byValue 12⟩ .low 14 5 9 3 29 19 14 14 [(0, 14)] low29_2Hard low29_2Cuts 4 6 = true
  := by decide +kernel

theorem low29_2Table : tinyAll false 29 low29_2Hard = true := by decide +kernel

def low29_3Hard : List Nat := [3180560]

def low29_3Cuts : Marks := [([], []),
  ([], [])]

theorem low29_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 389, byValue 12⟩ .low 14 5 9 3 29 19 14 14 [(0, 14)] low29_3Hard low29_3Cuts 6 8 = true
  := by decide +kernel

theorem low29_3Table : tinyAll false 29 low29_3Hard = true := by decide +kernel

def low29_4Hard : List Nat := [4748842]

def low29_4Cuts : Marks := [([], []),
  ([], [])]

theorem low29_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 389, byValue 12⟩ .low 14 5 9 3 29 19 14 14 [(0, 14)] low29_4Hard low29_4Cuts 8 10 = true
  := by decide +kernel

theorem low29_4Table : tinyAll false 29 low29_4Hard = true := by decide +kernel

def low29_5Hard : List Nat := [5862485, 6268105]

def low29_5Cuts : Marks := [([], []),
  ([], [])]

theorem low29_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 389, byValue 12⟩ .low 14 5 9 3 29 19 14 14 [(0, 14)] low29_5Hard low29_5Cuts 10 12 = true
  := by decide +kernel

theorem low29_5Table : tinyAll false 29 low29_5Hard = true := by decide +kernel

def low29_6Hard : List Nat := [7302139]

def low29_6Cuts : Marks := [([], []),
  ([], [])]

theorem low29_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 389, byValue 12⟩ .low 14 5 9 3 29 19 14 14 [(0, 14)] low29_6Hard low29_6Cuts 12 14 = true
  := by decide +kernel

theorem low29_6Table : tinyAll false 29 low29_6Hard = true := by decide +kernel

def low29_7Hard : List Nat := [7640705, 7912057]

def low29_7Cuts : Marks := [([], []),
  ([], [])]

theorem low29_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 389, byValue 12⟩ .low 14 5 9 3 29 19 14 14 [(0, 14)] low29_7Hard low29_7Cuts 14 16 = true
  := by decide +kernel

theorem low29_7Table : tinyAll false 29 low29_7Hard = true := by decide +kernel

def low30_0Hard : List Nat := [212801, 670517, 705025, 910856]

def low30_0Cuts : Marks := [([], []),
  ([], [])]

theorem low30_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 388, byValue 12⟩ .low 14 5 9 3 30 19 14 14 [(0, 14)] low30_0Hard low30_0Cuts 0 2 = true
  := by decide +kernel

theorem low30_0Table : tinyAll false 30 low30_0Hard = true := by decide +kernel

def low30_1Hard : List Nat := [1257468, 1592926, 1654408, 1967159, 2089422]

def low30_1Cuts : Marks := [([], []),
  ([], [])]

theorem low30_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 388, byValue 12⟩ .low 14 5 9 3 30 19 14 14 [(0, 14)] low30_1Hard low30_1Cuts 2 4 = true
  := by decide +kernel

theorem low30_1Table : tinyAll false 30 low30_1Hard = true := by decide +kernel

def low30_2Hard : List Nat := []

def low30_2Cuts : Marks := [([], []),
  ([], [])]

theorem low30_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 388, byValue 12⟩ .low 14 5 9 3 30 19 14 14 [(0, 14)] low30_2Hard low30_2Cuts 4 6 = true
  := by decide +kernel

theorem low30_2Table : tinyAll false 30 low30_2Hard = true := by decide +kernel

def low30_3Hard : List Nat := [3808733]

def low30_3Cuts : Marks := [([], []),
  ([], [])]

theorem low30_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 388, byValue 12⟩ .low 14 5 9 3 30 19 14 14 [(0, 14)] low30_3Hard low30_3Cuts 6 8 = true
  := by decide +kernel

theorem low30_3Table : tinyAll false 30 low30_3Hard = true := by decide +kernel

def low30_4Hard : List Nat := [4336392]

def low30_4Cuts : Marks := [([], []),
  ([], [])]

theorem low30_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 388, byValue 12⟩ .low 14 5 9 3 30 19 14 14 [(0, 14)] low30_4Hard low30_4Cuts 8 10 = true
  := by decide +kernel

theorem low30_4Table : tinyAll false 30 low30_4Hard = true := by decide +kernel

def low30_5Hard : List Nat := [5267102]

def low30_5Cuts : Marks := [([], []),
  ([], [])]

theorem low30_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 388, byValue 12⟩ .low 14 5 9 3 30 19 14 14 [(0, 14)] low30_5Hard low30_5Cuts 10 12 = true
  := by decide +kernel

theorem low30_5Table : tinyAll false 30 low30_5Hard = true := by decide +kernel

end AsIf.Digamma
