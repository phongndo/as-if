import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades low30, low31, low32, low33, low34, low35, low36, low37, low38, low39. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def low30_6Hard : List Nat := []

def low30_6Cuts : Marks := [([], []),
  ([], [])]

theorem low30_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 388, byValue 12⟩ .low 14 5 9 3 30 19 14 14 [(0, 14)] low30_6Hard low30_6Cuts 12 14 = true
  := by decide +kernel

theorem low30_6Table : tinyAll false 30 low30_6Hard = true := by decide +kernel

def low30_7Hard : List Nat := [8039262]

def low30_7Cuts : Marks := [([], []),
  ([], [])]

theorem low30_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 388, byValue 12⟩ .low 14 5 9 3 30 19 14 14 [(0, 14)] low30_7Hard low30_7Cuts 14 16 = true
  := by decide +kernel

theorem low30_7Table : tinyAll false 30 low30_7Hard = true := by decide +kernel

def low31_0Hard : List Nat := [184633, 669320]

def low31_0Cuts : Marks := [([], []),
  ([], [])]

theorem low31_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 387, byValue 12⟩ .low 14 5 9 3 31 19 14 14 [(0, 14)] low31_0Hard low31_0Cuts 0 2 = true
  := by decide +kernel

theorem low31_0Table : tinyAll false 31 low31_0Hard = true := by decide +kernel

def low31_1Hard : List Nat := []

def low31_1Cuts : Marks := [([], []),
  ([], [])]

theorem low31_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 387, byValue 12⟩ .low 14 5 9 3 31 19 14 14 [(0, 14)] low31_1Hard low31_1Cuts 2 4 = true
  := by decide +kernel

theorem low31_1Table : tinyAll false 31 low31_1Hard = true := by decide +kernel

def low31_2Hard : List Nat := [2225887]

def low31_2Cuts : Marks := [([], []),
  ([], [])]

theorem low31_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 387, byValue 12⟩ .low 14 5 9 3 31 19 14 14 [(0, 14)] low31_2Hard low31_2Cuts 4 6 = true
  := by decide +kernel

theorem low31_2Table : tinyAll false 31 low31_2Hard = true := by decide +kernel

def low31_3Hard : List Nat := [3149749, 3356201]

def low31_3Cuts : Marks := [([], []),
  ([], [])]

theorem low31_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 387, byValue 12⟩ .low 14 5 9 3 31 19 14 14 [(0, 14)] low31_3Hard low31_3Cuts 6 8 = true
  := by decide +kernel

theorem low31_3Table : tinyAll false 31 low31_3Hard = true := by decide +kernel

def low31_4Hard : List Nat := [4249800, 5044353, 5118200]

def low31_4Cuts : Marks := [([], []),
  ([], [])]

theorem low31_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 387, byValue 12⟩ .low 14 5 9 3 31 19 14 14 [(0, 14)] low31_4Hard low31_4Cuts 8 10 = true
  := by decide +kernel

theorem low31_4Table : tinyAll false 31 low31_4Hard = true := by decide +kernel

def low31_5Hard : List Nat := [5390291, 6145897]

def low31_5Cuts : Marks := [([], []),
  ([], [])]

theorem low31_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 387, byValue 12⟩ .low 14 5 9 3 31 19 14 14 [(0, 14)] low31_5Hard low31_5Cuts 10 12 = true
  := by decide +kernel

theorem low31_5Table : tinyAll false 31 low31_5Hard = true := by decide +kernel

def low31_6Hard : List Nat := []

def low31_6Cuts : Marks := [([], []),
  ([], [])]

theorem low31_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 387, byValue 12⟩ .low 14 5 9 3 31 19 14 14 [(0, 14)] low31_6Hard low31_6Cuts 12 14 = true
  := by decide +kernel

theorem low31_6Table : tinyAll false 31 low31_6Hard = true := by decide +kernel

def low31_7Hard : List Nat := []

def low31_7Cuts : Marks := [([], []),
  ([], [])]

theorem low31_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 387, byValue 12⟩ .low 14 5 9 3 31 19 14 14 [(0, 14)] low31_7Hard low31_7Cuts 14 16 = true
  := by decide +kernel

theorem low31_7Table : tinyAll false 31 low31_7Hard = true := by decide +kernel

def low32_0Hard : List Nat := [174271, 391924, 401491]

def low32_0Cuts : Marks := [([], []),
  ([], [])]

theorem low32_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 386, byValue 12⟩ .low 14 5 9 3 32 19 14 14 [(0, 14)] low32_0Hard low32_0Cuts 0 2 = true
  := by decide +kernel

theorem low32_0Table : tinyAll false 32 low32_0Hard = true := by decide +kernel

def low32_1Hard : List Nat := []

def low32_1Cuts : Marks := [([], []),
  ([], [])]

theorem low32_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 386, byValue 12⟩ .low 14 5 9 3 32 19 14 14 [(0, 14)] low32_1Hard low32_1Cuts 2 4 = true
  := by decide +kernel

theorem low32_1Table : tinyAll false 32 low32_1Hard = true := by decide +kernel

def low32_2Hard : List Nat := []

def low32_2Cuts : Marks := [([], []),
  ([], [])]

theorem low32_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 386, byValue 12⟩ .low 14 5 9 3 32 19 14 14 [(0, 14)] low32_2Hard low32_2Cuts 4 6 = true
  := by decide +kernel

theorem low32_2Table : tinyAll false 32 low32_2Hard = true := by decide +kernel

def low32_3Hard : List Nat := []

def low32_3Cuts : Marks := [([], []),
  ([], [])]

theorem low32_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 386, byValue 12⟩ .low 14 5 9 3 32 19 14 14 [(0, 14)] low32_3Hard low32_3Cuts 6 8 = true
  := by decide +kernel

theorem low32_3Table : tinyAll false 32 low32_3Hard = true := by decide +kernel

def low32_4Hard : List Nat := [5073464]

def low32_4Cuts : Marks := [([], []),
  ([], [])]

theorem low32_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 386, byValue 12⟩ .low 14 5 9 3 32 19 14 14 [(0, 14)] low32_4Hard low32_4Cuts 8 10 = true
  := by decide +kernel

theorem low32_4Table : tinyAll false 32 low32_4Hard = true := by decide +kernel

def low32_5Hard : List Nat := [5882501, 6119603]

def low32_5Cuts : Marks := [([], []),
  ([], [])]

theorem low32_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 386, byValue 12⟩ .low 14 5 9 3 32 19 14 14 [(0, 14)] low32_5Hard low32_5Cuts 10 12 = true
  := by decide +kernel

theorem low32_5Table : tinyAll false 32 low32_5Hard = true := by decide +kernel

def low32_6Hard : List Nat := [6963923, 7014376, 7116637]

def low32_6Cuts : Marks := [([], []),
  ([], [])]

theorem low32_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 386, byValue 12⟩ .low 14 5 9 3 32 19 14 14 [(0, 14)] low32_6Hard low32_6Cuts 12 14 = true
  := by decide +kernel

theorem low32_6Table : tinyAll false 32 low32_6Hard = true := by decide +kernel

def low32_7Hard : List Nat := [7728034]

def low32_7Cuts : Marks := [([], []),
  ([], [])]

theorem low32_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 386, byValue 12⟩ .low 14 5 9 3 32 19 14 14 [(0, 14)] low32_7Hard low32_7Cuts 14 16 = true
  := by decide +kernel

theorem low32_7Table : tinyAll false 32 low32_7Hard = true := by decide +kernel

def low33_0Hard : List Nat := []

def low33_0Cuts : Marks := [([], []),
  ([], [])]

theorem low33_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 385, byValue 12⟩ .low 14 5 9 3 33 19 14 14 [(0, 14)] low33_0Hard low33_0Cuts 0 2 = true
  := by decide +kernel

theorem low33_0Table : tinyAll false 33 low33_0Hard = true := by decide +kernel

def low33_1Hard : List Nat := [1369067]

def low33_1Cuts : Marks := [([], []),
  ([], [])]

theorem low33_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 385, byValue 12⟩ .low 14 5 9 3 33 19 14 14 [(0, 14)] low33_1Hard low33_1Cuts 2 4 = true
  := by decide +kernel

theorem low33_1Table : tinyAll false 33 low33_1Hard = true := by decide +kernel

def low33_2Hard : List Nat := [2279971]

def low33_2Cuts : Marks := [([], []),
  ([], [])]

theorem low33_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 385, byValue 12⟩ .low 14 5 9 3 33 19 14 14 [(0, 14)] low33_2Hard low33_2Cuts 4 6 = true
  := by decide +kernel

theorem low33_2Table : tinyAll false 33 low33_2Hard = true := by decide +kernel

def low33_3Hard : List Nat := [3594294]

def low33_3Cuts : Marks := [([], []),
  ([], [])]

theorem low33_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 385, byValue 12⟩ .low 14 5 9 3 33 19 14 14 [(0, 14)] low33_3Hard low33_3Cuts 6 8 = true
  := by decide +kernel

theorem low33_3Table : tinyAll false 33 low33_3Hard = true := by decide +kernel

def low33_4Hard : List Nat := [4694926]

def low33_4Cuts : Marks := [([], []),
  ([], [])]

theorem low33_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 385, byValue 12⟩ .low 14 5 9 3 33 19 14 14 [(0, 14)] low33_4Hard low33_4Cuts 8 10 = true
  := by decide +kernel

theorem low33_4Table : tinyAll false 33 low33_4Hard = true := by decide +kernel

def low33_5Hard : List Nat := []

def low33_5Cuts : Marks := [([], []),
  ([], [])]

theorem low33_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 385, byValue 12⟩ .low 14 5 9 3 33 19 14 14 [(0, 14)] low33_5Hard low33_5Cuts 10 12 = true
  := by decide +kernel

theorem low33_5Table : tinyAll false 33 low33_5Hard = true := by decide +kernel

def low33_6Hard : List Nat := [7051329]

def low33_6Cuts : Marks := [([], []),
  ([], [])]

theorem low33_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 385, byValue 12⟩ .low 14 5 9 3 33 19 14 14 [(0, 14)] low33_6Hard low33_6Cuts 12 14 = true
  := by decide +kernel

theorem low33_6Table : tinyAll false 33 low33_6Hard = true := by decide +kernel

def low33_7Hard : List Nat := []

def low33_7Cuts : Marks := [([], []),
  ([], [])]

theorem low33_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 385, byValue 12⟩ .low 14 5 9 3 33 19 14 14 [(0, 14)] low33_7Hard low33_7Cuts 14 16 = true
  := by decide +kernel

theorem low33_7Table : tinyAll false 33 low33_7Hard = true := by decide +kernel

def low34_0Hard : List Nat := [772618, 879369]

def low34_0Cuts : Marks := [([], []),
  ([], [])]

theorem low34_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 384, byValue 12⟩ .low 14 5 9 3 34 19 14 14 [(0, 14)] low34_0Hard low34_0Cuts 0 2 = true
  := by decide +kernel

theorem low34_0Table : tinyAll false 34 low34_0Hard = true := by decide +kernel

def low34_1Hard : List Nat := [1148009, 1477078]

def low34_1Cuts : Marks := [([], []),
  ([], [])]

theorem low34_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 384, byValue 12⟩ .low 14 5 9 3 34 19 14 14 [(0, 14)] low34_1Hard low34_1Cuts 2 4 = true
  := by decide +kernel

theorem low34_1Table : tinyAll false 34 low34_1Hard = true := by decide +kernel

def low34_2Hard : List Nat := [2854386]

def low34_2Cuts : Marks := [([], []),
  ([], [])]

theorem low34_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 384, byValue 12⟩ .low 14 5 9 3 34 19 14 14 [(0, 14)] low34_2Hard low34_2Cuts 4 6 = true
  := by decide +kernel

theorem low34_2Table : tinyAll false 34 low34_2Hard = true := by decide +kernel

def low34_3Hard : List Nat := []

def low34_3Cuts : Marks := [([], []),
  ([], [])]

theorem low34_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 384, byValue 12⟩ .low 14 5 9 3 34 19 14 14 [(0, 14)] low34_3Hard low34_3Cuts 6 8 = true
  := by decide +kernel

theorem low34_3Table : tinyAll false 34 low34_3Hard = true := by decide +kernel

def low34_4Hard : List Nat := [5190941]

def low34_4Cuts : Marks := [([], []),
  ([], [])]

theorem low34_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 384, byValue 12⟩ .low 14 5 9 3 34 19 14 14 [(0, 14)] low34_4Hard low34_4Cuts 8 10 = true
  := by decide +kernel

theorem low34_4Table : tinyAll false 34 low34_4Hard = true := by decide +kernel

def low34_5Hard : List Nat := []

def low34_5Cuts : Marks := [([], []),
  ([], [])]

theorem low34_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 384, byValue 12⟩ .low 14 5 9 3 34 19 14 14 [(0, 14)] low34_5Hard low34_5Cuts 10 12 = true
  := by decide +kernel

theorem low34_5Table : tinyAll false 34 low34_5Hard = true := by decide +kernel

def low34_6Hard : List Nat := []

def low34_6Cuts : Marks := [([], []),
  ([], [])]

theorem low34_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 384, byValue 12⟩ .low 14 5 9 3 34 19 14 14 [(0, 14)] low34_6Hard low34_6Cuts 12 14 = true
  := by decide +kernel

theorem low34_6Table : tinyAll false 34 low34_6Hard = true := by decide +kernel

def low34_7Hard : List Nat := [8306483]

def low34_7Cuts : Marks := [([], []),
  ([], [])]

theorem low34_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 384, byValue 12⟩ .low 14 5 9 3 34 19 14 14 [(0, 14)] low34_7Hard low34_7Cuts 14 16 = true
  := by decide +kernel

theorem low34_7Table : tinyAll false 34 low34_7Hard = true := by decide +kernel

def low35_0Hard : List Nat := [750195]

def low35_0Cuts : Marks := [([], []),
  ([], [])]

theorem low35_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 383, byValue 12⟩ .low 14 5 9 3 35 19 14 14 [(0, 14)] low35_0Hard low35_0Cuts 0 2 = true
  := by decide +kernel

theorem low35_0Table : tinyAll false 35 low35_0Hard = true := by decide +kernel

def low35_1Hard : List Nat := []

def low35_1Cuts : Marks := [([], []),
  ([], [])]

theorem low35_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 383, byValue 12⟩ .low 14 5 9 3 35 19 14 14 [(0, 14)] low35_1Hard low35_1Cuts 2 4 = true
  := by decide +kernel

theorem low35_1Table : tinyAll false 35 low35_1Hard = true := by decide +kernel

def low35_2Hard : List Nat := [2611586]

def low35_2Cuts : Marks := [([], []),
  ([], [])]

theorem low35_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 383, byValue 12⟩ .low 14 5 9 3 35 19 14 14 [(0, 14)] low35_2Hard low35_2Cuts 4 6 = true
  := by decide +kernel

theorem low35_2Table : tinyAll false 35 low35_2Hard = true := by decide +kernel

def low35_3Hard : List Nat := [3241745, 3298653, 3380656]

def low35_3Cuts : Marks := [([], []),
  ([], [])]

theorem low35_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 383, byValue 12⟩ .low 14 5 9 3 35 19 14 14 [(0, 14)] low35_3Hard low35_3Cuts 6 8 = true
  := by decide +kernel

theorem low35_3Table : tinyAll false 35 low35_3Hard = true := by decide +kernel

def low35_4Hard : List Nat := [5108784]

def low35_4Cuts : Marks := [([], []),
  ([], [])]

theorem low35_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 383, byValue 12⟩ .low 14 5 9 3 35 19 14 14 [(0, 14)] low35_4Hard low35_4Cuts 8 10 = true
  := by decide +kernel

theorem low35_4Table : tinyAll false 35 low35_4Hard = true := by decide +kernel

def low35_5Hard : List Nat := [5537785, 5771591, 6002141]

def low35_5Cuts : Marks := [([], []),
  ([], [])]

theorem low35_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 383, byValue 12⟩ .low 14 5 9 3 35 19 14 14 [(0, 14)] low35_5Hard low35_5Cuts 10 12 = true
  := by decide +kernel

theorem low35_5Table : tinyAll false 35 low35_5Hard = true := by decide +kernel

def low35_6Hard : List Nat := [7081238]

def low35_6Cuts : Marks := [([], []),
  ([], [])]

theorem low35_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 383, byValue 12⟩ .low 14 5 9 3 35 19 14 14 [(0, 14)] low35_6Hard low35_6Cuts 12 14 = true
  := by decide +kernel

theorem low35_6Table : tinyAll false 35 low35_6Hard = true := by decide +kernel

def low35_7Hard : List Nat := [8272942]

def low35_7Cuts : Marks := [([], []),
  ([], [])]

theorem low35_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 383, byValue 12⟩ .low 14 5 9 3 35 19 14 14 [(0, 14)] low35_7Hard low35_7Cuts 14 16 = true
  := by decide +kernel

theorem low35_7Table : tinyAll false 35 low35_7Hard = true := by decide +kernel

def low36_0Hard : List Nat := [108255, 280324, 344843, 541232, 704837]

def low36_0Cuts : Marks := [([], []),
  ([], [])]

theorem low36_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 382, byValue 12⟩ .low 14 5 9 3 36 19 14 14 [(0, 14)] low36_0Hard low36_0Cuts 0 2 = true
  := by decide +kernel

theorem low36_0Table : tinyAll false 36 low36_0Hard = true := by decide +kernel

def low36_1Hard : List Nat := [1281377, 1362824, 1601334]

def low36_1Cuts : Marks := [([], []),
  ([], [])]

theorem low36_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 382, byValue 12⟩ .low 14 5 9 3 36 19 14 14 [(0, 14)] low36_1Hard low36_1Cuts 2 4 = true
  := by decide +kernel

theorem low36_1Table : tinyAll false 36 low36_1Hard = true := by decide +kernel

def low36_2Hard : List Nat := []

def low36_2Cuts : Marks := [([], []),
  ([], [])]

theorem low36_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 382, byValue 12⟩ .low 14 5 9 3 36 19 14 14 [(0, 14)] low36_2Hard low36_2Cuts 4 6 = true
  := by decide +kernel

theorem low36_2Table : tinyAll false 36 low36_2Hard = true := by decide +kernel

def low36_3Hard : List Nat := [3330527, 3353714, 3499312]

def low36_3Cuts : Marks := [([], []),
  ([], [])]

theorem low36_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 382, byValue 12⟩ .low 14 5 9 3 36 19 14 14 [(0, 14)] low36_3Hard low36_3Cuts 6 8 = true
  := by decide +kernel

theorem low36_3Table : tinyAll false 36 low36_3Hard = true := by decide +kernel

def low36_4Hard : List Nat := [4983278]

def low36_4Cuts : Marks := [([], []),
  ([], [])]

theorem low36_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 382, byValue 12⟩ .low 14 5 9 3 36 19 14 14 [(0, 14)] low36_4Hard low36_4Cuts 8 10 = true
  := by decide +kernel

theorem low36_4Table : tinyAll false 36 low36_4Hard = true := by decide +kernel

def low36_5Hard : List Nat := [5526080, 6263657]

def low36_5Cuts : Marks := [([], []),
  ([], [])]

theorem low36_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 382, byValue 12⟩ .low 14 5 9 3 36 19 14 14 [(0, 14)] low36_5Hard low36_5Cuts 10 12 = true
  := by decide +kernel

theorem low36_5Table : tinyAll false 36 low36_5Hard = true := by decide +kernel

def low36_6Hard : List Nat := [6652463, 7091868]

def low36_6Cuts : Marks := [([], []),
  ([], [])]

theorem low36_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 382, byValue 12⟩ .low 14 5 9 3 36 19 14 14 [(0, 14)] low36_6Hard low36_6Cuts 12 14 = true
  := by decide +kernel

theorem low36_6Table : tinyAll false 36 low36_6Hard = true := by decide +kernel

def low36_7Hard : List Nat := []

def low36_7Cuts : Marks := [([], []),
  ([], [])]

theorem low36_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 382, byValue 12⟩ .low 14 5 9 3 36 19 14 14 [(0, 14)] low36_7Hard low36_7Cuts 14 16 = true
  := by decide +kernel

theorem low36_7Table : tinyAll false 36 low36_7Hard = true := by decide +kernel

def low37_0Hard : List Nat := [112212, 909728]

def low37_0Cuts : Marks := [([], []),
  ([], [])]

theorem low37_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 381, byValue 12⟩ .low 14 5 9 3 37 19 14 14 [(0, 14)] low37_0Hard low37_0Cuts 0 2 = true
  := by decide +kernel

theorem low37_0Table : tinyAll false 37 low37_0Hard = true := by decide +kernel

def low37_1Hard : List Nat := [1266146, 1799882]

def low37_1Cuts : Marks := [([], []),
  ([], [])]

theorem low37_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 381, byValue 12⟩ .low 14 5 9 3 37 19 14 14 [(0, 14)] low37_1Hard low37_1Cuts 2 4 = true
  := by decide +kernel

theorem low37_1Table : tinyAll false 37 low37_1Hard = true := by decide +kernel

def low37_2Hard : List Nat := [2138666, 2508405, 2702699]

def low37_2Cuts : Marks := [([], []),
  ([], [])]

theorem low37_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 381, byValue 12⟩ .low 14 5 9 3 37 19 14 14 [(0, 14)] low37_2Hard low37_2Cuts 4 6 = true
  := by decide +kernel

theorem low37_2Table : tinyAll false 37 low37_2Hard = true := by decide +kernel

def low37_3Hard : List Nat := []

def low37_3Cuts : Marks := [([], []),
  ([], [])]

theorem low37_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 381, byValue 12⟩ .low 14 5 9 3 37 19 14 14 [(0, 14)] low37_3Hard low37_3Cuts 6 8 = true
  := by decide +kernel

theorem low37_3Table : tinyAll false 37 low37_3Hard = true := by decide +kernel

def low37_4Hard : List Nat := []

def low37_4Cuts : Marks := [([], []),
  ([], [])]

theorem low37_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 381, byValue 12⟩ .low 14 5 9 3 37 19 14 14 [(0, 14)] low37_4Hard low37_4Cuts 8 10 = true
  := by decide +kernel

theorem low37_4Table : tinyAll false 37 low37_4Hard = true := by decide +kernel

def low37_5Hard : List Nat := []

def low37_5Cuts : Marks := [([], []),
  ([], [])]

theorem low37_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 381, byValue 12⟩ .low 14 5 9 3 37 19 14 14 [(0, 14)] low37_5Hard low37_5Cuts 10 12 = true
  := by decide +kernel

theorem low37_5Table : tinyAll false 37 low37_5Hard = true := by decide +kernel

def low37_6Hard : List Nat := [6483791]

def low37_6Cuts : Marks := [([], []),
  ([], [])]

theorem low37_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 381, byValue 12⟩ .low 14 5 9 3 37 19 14 14 [(0, 14)] low37_6Hard low37_6Cuts 12 14 = true
  := by decide +kernel

theorem low37_6Table : tinyAll false 37 low37_6Hard = true := by decide +kernel

def low37_7Hard : List Nat := []

def low37_7Cuts : Marks := [([], []),
  ([], [])]

theorem low37_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 381, byValue 12⟩ .low 14 5 9 3 37 19 14 14 [(0, 14)] low37_7Hard low37_7Cuts 14 16 = true
  := by decide +kernel

theorem low37_7Table : tinyAll false 37 low37_7Hard = true := by decide +kernel

def low38_0Hard : List Nat := []

def low38_0Cuts : Marks := [([], [(207644, 3430535416, 19), (325264, 3430314426, 12)]),
  ([], [(928279, 3429269090, 7)])]

theorem low38_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 380, byValue 12⟩ .low 14 5 9 3 38 19 14 14 [(0, 14)] low38_0Hard low38_0Cuts 0 2 = true
  := by decide +kernel

theorem low38_0Table : hardAll false 38 0 low38_0Hard = true := by decide +kernel

theorem low38_0Codes : codes false 38 0 low38_0Cuts = true := by decide +kernel

def low38_1Hard : List Nat := []

def low38_1Cuts : Marks := [([], [(1061077, 3429056808, 31), (1135953, 3428939727, 26)]),
  ([], [(1914321, 3427823405, 11)])]

theorem low38_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 380, byValue 12⟩ .low 14 5 9 3 38 19 14 14 [(0, 14)] low38_1Hard low38_1Cuts 2 4 = true
  := by decide +kernel

theorem low38_1Table : hardAll false 38 0 low38_1Hard = true := by decide +kernel

theorem low38_1Codes : codes false 38 0 low38_1Cuts = true := by decide +kernel

def low38_2Hard : List Nat := []

def low38_2Cuts : Marks := [([], [(2172848, 3427489033, 27), (2287300, 3427346175, 20), (2388182, 3427222771, 14)]),
  ([], [(2975596, 3426547737, 10)])]

theorem low38_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 380, byValue 12⟩ .low 14 5 9 3 38 19 14 14 [(0, 14)] low38_2Hard low38_2Cuts 4 6 = true
  := by decide +kernel

theorem low38_2Table : hardAll false 38 0 low38_2Hard = true := by decide +kernel

theorem low38_2Codes : codes false 38 0 low38_2Cuts = true := by decide +kernel

def low38_3Hard : List Nat := []

def low38_3Cuts : Marks := [([], [(3307692, 3426196106, 22)]),
  ([], [])]

theorem low38_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 380, byValue 12⟩ .low 14 5 9 3 38 19 14 14 [(0, 14)] low38_3Hard low38_3Cuts 6 8 = true
  := by decide +kernel

theorem low38_3Table : hardAll false 38 0 low38_3Hard = true := by decide +kernel

theorem low38_3Codes : codes false 38 0 low38_3Cuts = true := by decide +kernel

def low38_4Hard : List Nat := [4974893]

def low38_4Cuts : Marks := [([], []),
  ([(26, .cols .cell .cell)], [])]

theorem low38_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 380, byValue 12⟩ .low 14 5 9 3 38 19 14 14 [(0, 13), (0, 14)] low38_4Hard low38_4Cuts 8
  10 = true := by decide +kernel

theorem low38_4Table : hardAll false 38 0 low38_4Hard = true := by decide +kernel

theorem low38_4Codes : codes false 38 0 low38_4Cuts = true := by decide +kernel

def low38_5Hard : List Nat := []

def low38_5Cuts : Marks := [([], []),
  ([], [(5918364, 3424000443, 22)])]

theorem low38_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 380, byValue 12⟩ .low 14 5 9 3 38 19 14 14 [(0, 14)] low38_5Hard low38_5Cuts 10 12 = true
  := by decide +kernel

theorem low38_5Table : hardAll false 38 0 low38_5Hard = true := by decide +kernel

theorem low38_5Codes : codes false 38 0 low38_5Cuts = true := by decide +kernel

def low38_6Hard : List Nat := []

def low38_6Cuts : Marks := [([], [(6494530, 3423619626, 19)]),
  ([], [])]

theorem low38_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 380, byValue 12⟩ .low 14 5 9 3 38 19 14 14 [(0, 14)] low38_6Hard low38_6Cuts 12 14 = true
  := by decide +kernel

theorem low38_6Table : hardAll false 38 0 low38_6Hard = true := by decide +kernel

theorem low38_6Codes : codes false 38 0 low38_6Cuts = true := by decide +kernel

def low38_7Hard : List Nat := []

def low38_7Cuts : Marks := [([], []),
  ([], [])]

theorem low38_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 380, byValue 12⟩ .low 14 5 9 3 38 19 14 14 [(0, 14)] low38_7Hard low38_7Cuts 14 16 = true
  := by decide +kernel

theorem low38_7Table : hardAll false 38 0 low38_7Hard = true := by decide +kernel

theorem low38_7Codes : codes false 38 0 low38_7Cuts = true := by decide +kernel

def low39_0Hard : List Nat := []

def low39_0Cuts : Marks := [([], []),
  ([], [])]

theorem low39_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 379, byValue 12⟩ .low 14 5 9 3 39 19 14 14 [(0, 14)] low39_0Hard low39_0Cuts 0 2 = true
  := by decide +kernel

theorem low39_0Table : hardAll false 39 0 low39_0Hard = true := by decide +kernel

theorem low39_0Codes : codes false 39 0 low39_0Cuts = true := by decide +kernel

def low39_1Hard : List Nat := []

def low39_1Cuts : Marks := [([], [(1303513, 3420295662, 16)]),
  ([], [(1612194, 3419847468, 29), (2066598, 3419235845, 1)])]

theorem low39_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 379, byValue 12⟩ .low 14 5 9 3 39 19 14 14 [(0, 14)] low39_1Hard low39_1Cuts 2 4 = true
  := by decide +kernel

theorem low39_1Table : hardAll false 39 0 low39_1Hard = true := by decide +kernel

theorem low39_1Codes : codes false 39 0 low39_1Cuts = true := by decide +kernel

def low39_2Hard : List Nat := []

def low39_2Cuts : Marks := [([], [(2575443, 3418611115, 2), (2601935, 3418580174, 1)]),
  ([], [(2680331, 3418489480, 28), (2918137, 3418222063, 13)])]

theorem low39_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 379, byValue 12⟩ .low 14 5 9 3 39 19 14 14 [(0, 14)] low39_2Hard low39_2Cuts 4 6 = true
  := by decide +kernel

theorem low39_2Table : hardAll false 39 0 low39_2Hard = true := by decide +kernel

theorem low39_2Codes : codes false 39 0 low39_2Cuts = true := by decide +kernel

def low39_3Hard : List Nat := []

def low39_3Cuts : Marks := [([], [(3185088, 3417934965, 29)]),
  ([], [])]

theorem low39_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 379, byValue 12⟩ .low 14 5 9 3 39 19 14 14 [(0, 14)] low39_3Hard low39_3Cuts 6 8 = true
  := by decide +kernel

theorem low39_3Table : hardAll false 39 0 low39_3Hard = true := by decide +kernel

theorem low39_3Codes : codes false 39 0 low39_3Cuts = true := by decide +kernel

def low39_4Hard : List Nat := []

def low39_4Cuts : Marks := [([], []),
  ([], [(4768460, 3416471569, 28)])]

theorem low39_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 379, byValue 12⟩ .low 14 5 9 3 39 19 14 14 [(0, 14)] low39_4Hard low39_4Cuts 8 10 = true
  := by decide +kernel

theorem low39_4Table : hardAll false 39 0 low39_4Hard = true := by decide +kernel

theorem low39_4Codes : codes false 39 0 low39_4Cuts = true := by decide +kernel

def low39_5Hard : List Nat := []

def low39_5Cuts : Marks := [([], []),
  ([], [])]

theorem low39_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 379, byValue 12⟩ .low 14 5 9 3 39 19 14 14 [(0, 14)] low39_5Hard low39_5Cuts 10 12 = true
  := by decide +kernel

theorem low39_5Table : hardAll false 39 0 low39_5Hard = true := by decide +kernel

theorem low39_5Codes : codes false 39 0 low39_5Cuts = true := by decide +kernel

def low39_6Hard : List Nat := []

def low39_6Cuts : Marks := [([], []),
  ([], [(6833310, 3415020561, 30)])]

theorem low39_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 379, byValue 12⟩ .low 14 5 9 3 39 19 14 14 [(0, 14)] low39_6Hard low39_6Cuts 12 14 = true
  := by decide +kernel

theorem low39_6Table : hardAll false 39 0 low39_6Hard = true := by decide +kernel

theorem low39_6Codes : codes false 39 0 low39_6Cuts = true := by decide +kernel

end AsIf.Digamma
