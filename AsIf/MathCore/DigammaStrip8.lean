import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades left28, left29, left30, left31, left32, left33, left34, left35, left36, left37. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def left28_4Hard : List Nat := [4775999, 5043453]

def left28_4Cuts : Marks := [([], []),
  ([], [])]

theorem left28_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 390, byValue 12⟩ .left 14 5 8 3 28 19 14 14 [(0, 14)] left28_4Hard left28_4Cuts 8 10 =
  true := by decide +kernel

theorem left28_4Table : tinyAll true 28 left28_4Hard = true := by decide +kernel

def left28_5Hard : List Nat := [5280977]

def left28_5Cuts : Marks := [([], []),
  ([], [])]

theorem left28_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 390, byValue 12⟩ .left 14 5 8 3 28 19 14 14 [(0, 14)] left28_5Hard left28_5Cuts 10 12 =
  true := by decide +kernel

theorem left28_5Table : tinyAll true 28 left28_5Hard = true := by decide +kernel

def left28_6Hard : List Nat := [6758331, 7092326, 7230286]

def left28_6Cuts : Marks := [([], []),
  ([], [])]

theorem left28_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 390, byValue 12⟩ .left 14 5 8 3 28 19 14 14 [(0, 14)] left28_6Hard left28_6Cuts 12 14 =
  true := by decide +kernel

theorem left28_6Table : tinyAll true 28 left28_6Hard = true := by decide +kernel

def left28_7Hard : List Nat := [7566360, 7660591]

def left28_7Cuts : Marks := [([], []),
  ([], [])]

theorem left28_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 390, byValue 12⟩ .left 14 5 8 3 28 19 14 14 [(0, 14)] left28_7Hard left28_7Cuts 14 16 =
  true := by decide +kernel

theorem left28_7Table : tinyAll true 28 left28_7Hard = true := by decide +kernel

def left29_0Hard : List Nat := [13362, 31953, 34676, 395478, 1012296]

def left29_0Cuts : Marks := [([], []),
  ([], [])]

theorem left29_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 389, byValue 12⟩ .left 14 5 8 3 29 19 14 14 [(0, 14)] left29_0Hard left29_0Cuts 0 2 =
  true := by decide +kernel

theorem left29_0Table : tinyAll true 29 left29_0Hard = true := by decide +kernel

def left29_1Hard : List Nat := [1143292, 1636721, 1711427]

def left29_1Cuts : Marks := [([], []),
  ([], [])]

theorem left29_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 389, byValue 12⟩ .left 14 5 8 3 29 19 14 14 [(0, 14)] left29_1Hard left29_1Cuts 2 4 =
  true := by decide +kernel

theorem left29_1Table : tinyAll true 29 left29_1Hard = true := by decide +kernel

def left29_2Hard : List Nat := [2634548, 2890405, 2913918]

def left29_2Cuts : Marks := [([], []),
  ([], [])]

theorem left29_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 389, byValue 12⟩ .left 14 5 8 3 29 19 14 14 [(0, 14)] left29_2Hard left29_2Cuts 4 6 =
  true := by decide +kernel

theorem left29_2Table : tinyAll true 29 left29_2Hard = true := by decide +kernel

def left29_3Hard : List Nat := [3388668, 3718568, 4179447]

def left29_3Cuts : Marks := [([], []),
  ([], [])]

theorem left29_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 389, byValue 12⟩ .left 14 5 8 3 29 19 14 14 [(0, 14)] left29_3Hard left29_3Cuts 6 8 =
  true := by decide +kernel

theorem left29_3Table : tinyAll true 29 left29_3Hard = true := by decide +kernel

def left29_4Hard : List Nat := []

def left29_4Cuts : Marks := [([], []),
  ([], [])]

theorem left29_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 389, byValue 12⟩ .left 14 5 8 3 29 19 14 14 [(0, 14)] left29_4Hard left29_4Cuts 8 10 =
  true := by decide +kernel

theorem left29_4Table : tinyAll true 29 left29_4Hard = true := by decide +kernel

def left29_5Hard : List Nat := []

def left29_5Cuts : Marks := [([], []),
  ([], [])]

theorem left29_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 389, byValue 12⟩ .left 14 5 8 3 29 19 14 14 [(0, 14)] left29_5Hard left29_5Cuts 10 12 =
  true := by decide +kernel

theorem left29_5Table : tinyAll true 29 left29_5Hard = true := by decide +kernel

def left29_6Hard : List Nat := [6670063]

def left29_6Cuts : Marks := [([], []),
  ([], [])]

theorem left29_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 389, byValue 12⟩ .left 14 5 8 3 29 19 14 14 [(0, 14)] left29_6Hard left29_6Cuts 12 14 =
  true := by decide +kernel

theorem left29_6Table : tinyAll true 29 left29_6Hard = true := by decide +kernel

def left29_7Hard : List Nat := []

def left29_7Cuts : Marks := [([], []),
  ([], [])]

theorem left29_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 389, byValue 12⟩ .left 14 5 8 3 29 19 14 14 [(0, 14)] left29_7Hard left29_7Cuts 14 16 =
  true := by decide +kernel

theorem left29_7Table : tinyAll true 29 left29_7Hard = true := by decide +kernel

def left30_0Hard : List Nat := [44541, 684708]

def left30_0Cuts : Marks := [([], []),
  ([], [])]

theorem left30_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 388, byValue 12⟩ .left 14 5 8 3 30 19 14 14 [(0, 14)] left30_0Hard left30_0Cuts 0 2 =
  true := by decide +kernel

theorem left30_0Table : tinyAll true 30 left30_0Hard = true := by decide +kernel

def left30_1Hard : List Nat := []

def left30_1Cuts : Marks := [([], []),
  ([], [])]

theorem left30_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 388, byValue 12⟩ .left 14 5 8 3 30 19 14 14 [(0, 14)] left30_1Hard left30_1Cuts 2 4 =
  true := by decide +kernel

theorem left30_1Table : tinyAll true 30 left30_1Hard = true := by decide +kernel

def left30_2Hard : List Nat := [2752484]

def left30_2Cuts : Marks := [([], []),
  ([], [])]

theorem left30_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 388, byValue 12⟩ .left 14 5 8 3 30 19 14 14 [(0, 14)] left30_2Hard left30_2Cuts 4 6 =
  true := by decide +kernel

theorem left30_2Table : tinyAll true 30 left30_2Hard = true := by decide +kernel

def left30_3Hard : List Nat := [3322358, 3416156, 3898941]

def left30_3Cuts : Marks := [([], []),
  ([], [])]

theorem left30_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 388, byValue 12⟩ .left 14 5 8 3 30 19 14 14 [(0, 14)] left30_3Hard left30_3Cuts 6 8 =
  true := by decide +kernel

theorem left30_3Table : tinyAll true 30 left30_3Hard = true := by decide +kernel

def left30_4Hard : List Nat := [4496241]

def left30_4Cuts : Marks := [([], []),
  ([], [])]

theorem left30_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 388, byValue 12⟩ .left 14 5 8 3 30 19 14 14 [(0, 14)] left30_4Hard left30_4Cuts 8 10 =
  true := by decide +kernel

theorem left30_4Table : tinyAll true 30 left30_4Hard = true := by decide +kernel

def left30_5Hard : List Nat := [5419092]

def left30_5Cuts : Marks := [([], []),
  ([], [])]

theorem left30_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 388, byValue 12⟩ .left 14 5 8 3 30 19 14 14 [(0, 14)] left30_5Hard left30_5Cuts 10 12 =
  true := by decide +kernel

theorem left30_5Table : tinyAll true 30 left30_5Hard = true := by decide +kernel

def left30_6Hard : List Nat := [6960447]

def left30_6Cuts : Marks := [([], []),
  ([], [])]

theorem left30_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 388, byValue 12⟩ .left 14 5 8 3 30 19 14 14 [(0, 14)] left30_6Hard left30_6Cuts 12 14 =
  true := by decide +kernel

theorem left30_6Table : tinyAll true 30 left30_6Hard = true := by decide +kernel

def left30_7Hard : List Nat := [7693503, 7974305]

def left30_7Cuts : Marks := [([], []),
  ([], [])]

theorem left30_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 388, byValue 12⟩ .left 14 5 8 3 30 19 14 14 [(0, 14)] left30_7Hard left30_7Cuts 14 16 =
  true := by decide +kernel

theorem left30_7Table : tinyAll true 30 left30_7Hard = true := by decide +kernel

def left31_0Hard : List Nat := [398963, 426722, 609564]

def left31_0Cuts : Marks := [([], []),
  ([], [])]

theorem left31_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 387, byValue 12⟩ .left 14 5 8 3 31 19 14 14 [(0, 14)] left31_0Hard left31_0Cuts 0 2 =
  true := by decide +kernel

theorem left31_0Table : tinyAll true 31 left31_0Hard = true := by decide +kernel

def left31_1Hard : List Nat := [1160947, 1279954]

def left31_1Cuts : Marks := [([], []),
  ([], [])]

theorem left31_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 387, byValue 12⟩ .left 14 5 8 3 31 19 14 14 [(0, 14)] left31_1Hard left31_1Cuts 2 4 =
  true := by decide +kernel

theorem left31_1Table : tinyAll true 31 left31_1Hard = true := by decide +kernel

def left31_2Hard : List Nat := []

def left31_2Cuts : Marks := [([], []),
  ([], [])]

theorem left31_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 387, byValue 12⟩ .left 14 5 8 3 31 19 14 14 [(0, 14)] left31_2Hard left31_2Cuts 4 6 =
  true := by decide +kernel

theorem left31_2Table : tinyAll true 31 left31_2Hard = true := by decide +kernel

def left31_3Hard : List Nat := [3528165, 3877595]

def left31_3Cuts : Marks := [([], []),
  ([], [])]

theorem left31_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 387, byValue 12⟩ .left 14 5 8 3 31 19 14 14 [(0, 14)] left31_3Hard left31_3Cuts 6 8 =
  true := by decide +kernel

theorem left31_3Table : tinyAll true 31 left31_3Hard = true := by decide +kernel

def left31_4Hard : List Nat := [4789065]

def left31_4Cuts : Marks := [([], []),
  ([], [])]

theorem left31_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 387, byValue 12⟩ .left 14 5 8 3 31 19 14 14 [(0, 14)] left31_4Hard left31_4Cuts 8 10 =
  true := by decide +kernel

theorem left31_4Table : tinyAll true 31 left31_4Hard = true := by decide +kernel

def left31_5Hard : List Nat := []

def left31_5Cuts : Marks := [([], []),
  ([], [])]

theorem left31_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 387, byValue 12⟩ .left 14 5 8 3 31 19 14 14 [(0, 14)] left31_5Hard left31_5Cuts 10 12 =
  true := by decide +kernel

theorem left31_5Table : tinyAll true 31 left31_5Hard = true := by decide +kernel

def left31_6Hard : List Nat := []

def left31_6Cuts : Marks := [([], []),
  ([], [])]

theorem left31_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 387, byValue 12⟩ .left 14 5 8 3 31 19 14 14 [(0, 14)] left31_6Hard left31_6Cuts 12 14 =
  true := by decide +kernel

theorem left31_6Table : tinyAll true 31 left31_6Hard = true := by decide +kernel

def left31_7Hard : List Nat := [7416732, 8297908]

def left31_7Cuts : Marks := [([], []),
  ([], [])]

theorem left31_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 387, byValue 12⟩ .left 14 5 8 3 31 19 14 14 [(0, 14)] left31_7Hard left31_7Cuts 14 16 =
  true := by decide +kernel

theorem left31_7Table : tinyAll true 31 left31_7Hard = true := by decide +kernel

def left32_0Hard : List Nat := [206005, 370005, 825865, 1016179]

def left32_0Cuts : Marks := [([], []),
  ([], [])]

theorem left32_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 386, byValue 12⟩ .left 14 5 8 3 32 19 14 14 [(0, 14)] left32_0Hard left32_0Cuts 0 2 =
  true := by decide +kernel

theorem left32_0Table : tinyAll true 32 left32_0Hard = true := by decide +kernel

def left32_1Hard : List Nat := [1071770, 1202972, 1558976, 1795720, 2028244]

def left32_1Cuts : Marks := [([(28, .cols .cell .cell)], []),
  ([], [])]

theorem left32_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 386, byValue 12⟩ .left 14 5 8 3 32 19 14 14 [(0, 13), (0, 14)] left32_1Hard left32_1Cuts
  2 4 = true := by decide +kernel

theorem left32_1Table : tinyAll true 32 left32_1Hard = true := by decide +kernel

def left32_2Hard : List Nat := [2412319]

def left32_2Cuts : Marks := [([], []),
  ([], [])]

theorem left32_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 386, byValue 12⟩ .left 14 5 8 3 32 19 14 14 [(0, 14)] left32_2Hard left32_2Cuts 4 6 =
  true := by decide +kernel

theorem left32_2Table : tinyAll true 32 left32_2Hard = true := by decide +kernel

def left32_3Hard : List Nat := [3615544, 3900133, 4143795]

def left32_3Cuts : Marks := [([], []),
  ([], [])]

theorem left32_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 386, byValue 12⟩ .left 14 5 8 3 32 19 14 14 [(0, 14)] left32_3Hard left32_3Cuts 6 8 =
  true := by decide +kernel

theorem left32_3Table : tinyAll true 32 left32_3Hard = true := by decide +kernel

def left32_4Hard : List Nat := [4261453]

def left32_4Cuts : Marks := [([], []),
  ([], [])]

theorem left32_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 386, byValue 12⟩ .left 14 5 8 3 32 19 14 14 [(0, 14)] left32_4Hard left32_4Cuts 8 10 =
  true := by decide +kernel

theorem left32_4Table : tinyAll true 32 left32_4Hard = true := by decide +kernel

def left32_5Hard : List Nat := [5805542]

def left32_5Cuts : Marks := [([], []),
  ([], [])]

theorem left32_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 386, byValue 12⟩ .left 14 5 8 3 32 19 14 14 [(0, 14)] left32_5Hard left32_5Cuts 10 12 =
  true := by decide +kernel

theorem left32_5Table : tinyAll true 32 left32_5Hard = true := by decide +kernel

def left32_6Hard : List Nat := []

def left32_6Cuts : Marks := [([], []),
  ([], [])]

theorem left32_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 386, byValue 12⟩ .left 14 5 8 3 32 19 14 14 [(0, 14)] left32_6Hard left32_6Cuts 12 14 =
  true := by decide +kernel

theorem left32_6Table : tinyAll true 32 left32_6Hard = true := by decide +kernel

def left32_7Hard : List Nat := []

def left32_7Cuts : Marks := [([], []),
  ([], [])]

theorem left32_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 386, byValue 12⟩ .left 14 5 8 3 32 19 14 14 [(0, 14)] left32_7Hard left32_7Cuts 14 16 =
  true := by decide +kernel

theorem left32_7Table : tinyAll true 32 left32_7Hard = true := by decide +kernel

def left33_0Hard : List Nat := [434807, 844071]

def left33_0Cuts : Marks := [([(31, .cols .cell .cell)], []),
  ([], [])]

theorem left33_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 385, byValue 12⟩ .left 14 5 8 3 33 19 14 14 [(0, 13), (0, 14)] left33_0Hard left33_0Cuts
  0 2 = true := by decide +kernel

theorem left33_0Table : tinyAll true 33 left33_0Hard = true := by decide +kernel

def left33_1Hard : List Nat := [1141315, 1292652]

def left33_1Cuts : Marks := [([], []),
  ([], [])]

theorem left33_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 385, byValue 12⟩ .left 14 5 8 3 33 19 14 14 [(0, 14)] left33_1Hard left33_1Cuts 2 4 =
  true := by decide +kernel

theorem left33_1Table : tinyAll true 33 left33_1Hard = true := by decide +kernel

def left33_2Hard : List Nat := [3061245]

def left33_2Cuts : Marks := [([], []),
  ([], [])]

theorem left33_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 385, byValue 12⟩ .left 14 5 8 3 33 19 14 14 [(0, 14)] left33_2Hard left33_2Cuts 4 6 =
  true := by decide +kernel

theorem left33_2Table : tinyAll true 33 left33_2Hard = true := by decide +kernel

def left33_3Hard : List Nat := [3378864]

def left33_3Cuts : Marks := [([], []),
  ([], [])]

theorem left33_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 385, byValue 12⟩ .left 14 5 8 3 33 19 14 14 [(0, 14)] left33_3Hard left33_3Cuts 6 8 =
  true := by decide +kernel

theorem left33_3Table : tinyAll true 33 left33_3Hard = true := by decide +kernel

def left33_4Hard : List Nat := [5035256, 5196011]

def left33_4Cuts : Marks := [([], []),
  ([], [])]

theorem left33_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 385, byValue 12⟩ .left 14 5 8 3 33 19 14 14 [(0, 14)] left33_4Hard left33_4Cuts 8 10 =
  true := by decide +kernel

theorem left33_4Table : tinyAll true 33 left33_4Hard = true := by decide +kernel

def left33_5Hard : List Nat := [5518949]

def left33_5Cuts : Marks := [([], []),
  ([], [])]

theorem left33_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 385, byValue 12⟩ .left 14 5 8 3 33 19 14 14 [(0, 14)] left33_5Hard left33_5Cuts 10 12 =
  true := by decide +kernel

theorem left33_5Table : tinyAll true 33 left33_5Hard = true := by decide +kernel

def left33_6Hard : List Nat := []

def left33_6Cuts : Marks := [([], []),
  ([], [])]

theorem left33_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 385, byValue 12⟩ .left 14 5 8 3 33 19 14 14 [(0, 14)] left33_6Hard left33_6Cuts 12 14 =
  true := by decide +kernel

theorem left33_6Table : tinyAll true 33 left33_6Hard = true := by decide +kernel

def left33_7Hard : List Nat := [7656904, 7791441, 8116983, 8388219]

def left33_7Cuts : Marks := [([], []),
  ([], [])]

theorem left33_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 385, byValue 12⟩ .left 14 5 8 3 33 19 14 14 [(0, 14)] left33_7Hard left33_7Cuts 14 16 =
  true := by decide +kernel

theorem left33_7Table : tinyAll true 33 left33_7Hard = true := by decide +kernel

def left34_0Hard : List Nat := []

def left34_0Cuts : Marks := [([], []),
  ([], [])]

theorem left34_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 384, byValue 12⟩ .left 14 5 8 3 34 19 14 14 [(0, 14)] left34_0Hard left34_0Cuts 0 2 =
  true := by decide +kernel

theorem left34_0Table : tinyAll true 34 left34_0Hard = true := by decide +kernel

def left34_1Hard : List Nat := [1423239, 1504792, 1645145, 1735870]

def left34_1Cuts : Marks := [([], []),
  ([], [])]

theorem left34_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 384, byValue 12⟩ .left 14 5 8 3 34 19 14 14 [(0, 14)] left34_1Hard left34_1Cuts 2 4 =
  true := by decide +kernel

theorem left34_1Table : tinyAll true 34 left34_1Hard = true := by decide +kernel

def left34_2Hard : List Nat := [3137371]

def left34_2Cuts : Marks := [([], []),
  ([], [])]

theorem left34_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 384, byValue 12⟩ .left 14 5 8 3 34 19 14 14 [(0, 14)] left34_2Hard left34_2Cuts 4 6 =
  true := by decide +kernel

theorem left34_2Table : tinyAll true 34 left34_2Hard = true := by decide +kernel

def left34_3Hard : List Nat := []

def left34_3Cuts : Marks := [([], []),
  ([], [])]

theorem left34_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 384, byValue 12⟩ .left 14 5 8 3 34 19 14 14 [(0, 14)] left34_3Hard left34_3Cuts 6 8 =
  true := by decide +kernel

theorem left34_3Table : tinyAll true 34 left34_3Hard = true := by decide +kernel

def left34_4Hard : List Nat := [4436809, 4619433]

def left34_4Cuts : Marks := [([], []),
  ([], [])]

theorem left34_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 384, byValue 12⟩ .left 14 5 8 3 34 19 14 14 [(0, 14)] left34_4Hard left34_4Cuts 8 10 =
  true := by decide +kernel

theorem left34_4Table : tinyAll true 34 left34_4Hard = true := by decide +kernel

def left34_5Hard : List Nat := [6012101]

def left34_5Cuts : Marks := [([], []),
  ([], [])]

theorem left34_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 384, byValue 12⟩ .left 14 5 8 3 34 19 14 14 [(0, 14)] left34_5Hard left34_5Cuts 10 12 =
  true := by decide +kernel

theorem left34_5Table : tinyAll true 34 left34_5Hard = true := by decide +kernel

def left34_6Hard : List Nat := [7304130]

def left34_6Cuts : Marks := [([], []),
  ([], [])]

theorem left34_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 384, byValue 12⟩ .left 14 5 8 3 34 19 14 14 [(0, 14)] left34_6Hard left34_6Cuts 12 14 =
  true := by decide +kernel

theorem left34_6Table : tinyAll true 34 left34_6Hard = true := by decide +kernel

def left34_7Hard : List Nat := []

def left34_7Cuts : Marks := [([], []),
  ([], [])]

theorem left34_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 384, byValue 12⟩ .left 14 5 8 3 34 19 14 14 [(0, 14)] left34_7Hard left34_7Cuts 14 16 =
  true := by decide +kernel

theorem left34_7Table : tinyAll true 34 left34_7Hard = true := by decide +kernel

def left35_0Hard : List Nat := [36803, 88972, 708543, 745204, 975197]

def left35_0Cuts : Marks := [([], []),
  ([], [])]

theorem left35_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 383, byValue 12⟩ .left 14 5 8 3 35 19 14 14 [(0, 14)] left35_0Hard left35_0Cuts 0 2 =
  true := by decide +kernel

theorem left35_0Table : tinyAll true 35 left35_0Hard = true := by decide +kernel

def left35_1Hard : List Nat := [1369228, 1396244, 1625572, 1670564]

def left35_1Cuts : Marks := [([], []),
  ([], [])]

theorem left35_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 383, byValue 12⟩ .left 14 5 8 3 35 19 14 14 [(0, 14)] left35_1Hard left35_1Cuts 2 4 =
  true := by decide +kernel

theorem left35_1Table : tinyAll true 35 left35_1Hard = true := by decide +kernel

def left35_2Hard : List Nat := [2646389, 2762899, 2775362]

def left35_2Cuts : Marks := [([], []),
  ([], [])]

theorem left35_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 383, byValue 12⟩ .left 14 5 8 3 35 19 14 14 [(0, 14)] left35_2Hard left35_2Cuts 4 6 =
  true := by decide +kernel

theorem left35_2Table : tinyAll true 35 left35_2Hard = true := by decide +kernel

def left35_3Hard : List Nat := [3757836, 4002132, 4064520]

def left35_3Cuts : Marks := [([], []),
  ([], [])]

theorem left35_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 383, byValue 12⟩ .left 14 5 8 3 35 19 14 14 [(0, 14)] left35_3Hard left35_3Cuts 6 8 =
  true := by decide +kernel

theorem left35_3Table : tinyAll true 35 left35_3Hard = true := by decide +kernel

def left35_4Hard : List Nat := [5043494]

def left35_4Cuts : Marks := [([], []),
  ([], [])]

theorem left35_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 383, byValue 12⟩ .left 14 5 8 3 35 19 14 14 [(0, 14)] left35_4Hard left35_4Cuts 8 10 =
  true := by decide +kernel

theorem left35_4Table : tinyAll true 35 left35_4Hard = true := by decide +kernel

def left35_5Hard : List Nat := [5782263]

def left35_5Cuts : Marks := [([], []),
  ([], [])]

theorem left35_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 383, byValue 12⟩ .left 14 5 8 3 35 19 14 14 [(0, 14)] left35_5Hard left35_5Cuts 10 12 =
  true := by decide +kernel

theorem left35_5Table : tinyAll true 35 left35_5Hard = true := by decide +kernel

def left35_6Hard : List Nat := [6813797]

def left35_6Cuts : Marks := [([], []),
  ([], [])]

theorem left35_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 383, byValue 12⟩ .left 14 5 8 3 35 19 14 14 [(0, 14)] left35_6Hard left35_6Cuts 12 14 =
  true := by decide +kernel

theorem left35_6Table : tinyAll true 35 left35_6Hard = true := by decide +kernel

def left35_7Hard : List Nat := []

def left35_7Cuts : Marks := [([], []),
  ([], [])]

theorem left35_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 383, byValue 12⟩ .left 14 5 8 3 35 19 14 14 [(0, 14)] left35_7Hard left35_7Cuts 14 16 =
  true := by decide +kernel

theorem left35_7Table : tinyAll true 35 left35_7Hard = true := by decide +kernel

def left36_0Hard : List Nat := [41497, 298262, 298573, 509582]

def left36_0Cuts : Marks := [([(32, .cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) .cell) .cell)], []),
  ([], [])]

theorem left36_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 382, byValue 12⟩ .left 14 5 8 3 36 19 14 14 [(0, 8), (0, 9), (0, 10), (0, 11), (0, 12),
  (0, 13), (0, 14)] left36_0Hard left36_0Cuts 0 2 = true := by decide +kernel

theorem left36_0Table : tinyAll true 36 left36_0Hard = true := by decide +kernel

def left36_1Hard : List Nat := []

def left36_1Cuts : Marks := [([], []),
  ([], [])]

theorem left36_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 382, byValue 12⟩ .left 14 5 8 3 36 19 14 14 [(0, 14)] left36_1Hard left36_1Cuts 2 4 =
  true := by decide +kernel

theorem left36_1Table : tinyAll true 36 left36_1Hard = true := by decide +kernel

def left36_2Hard : List Nat := [3096309]

def left36_2Cuts : Marks := [([], []),
  ([], [])]

theorem left36_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 382, byValue 12⟩ .left 14 5 8 3 36 19 14 14 [(0, 14)] left36_2Hard left36_2Cuts 4 6 =
  true := by decide +kernel

theorem left36_2Table : tinyAll true 36 left36_2Hard = true := by decide +kernel

def left36_3Hard : List Nat := [3151557]

def left36_3Cuts : Marks := [([], []),
  ([], [])]

theorem left36_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 382, byValue 12⟩ .left 14 5 8 3 36 19 14 14 [(0, 14)] left36_3Hard left36_3Cuts 6 8 =
  true := by decide +kernel

theorem left36_3Table : tinyAll true 36 left36_3Hard = true := by decide +kernel

def left36_4Hard : List Nat := []

def left36_4Cuts : Marks := [([], []),
  ([], [])]

theorem left36_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 382, byValue 12⟩ .left 14 5 8 3 36 19 14 14 [(0, 14)] left36_4Hard left36_4Cuts 8 10 =
  true := by decide +kernel

theorem left36_4Table : tinyAll true 36 left36_4Hard = true := by decide +kernel

def left36_5Hard : List Nat := [5690031]

def left36_5Cuts : Marks := [([], []),
  ([], [])]

theorem left36_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 382, byValue 12⟩ .left 14 5 8 3 36 19 14 14 [(0, 14)] left36_5Hard left36_5Cuts 10 12 =
  true := by decide +kernel

theorem left36_5Table : tinyAll true 36 left36_5Hard = true := by decide +kernel

def left36_6Hard : List Nat := [6408873]

def left36_6Cuts : Marks := [([], []),
  ([], [])]

theorem left36_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 382, byValue 12⟩ .left 14 5 8 3 36 19 14 14 [(0, 14)] left36_6Hard left36_6Cuts 12 14 =
  true := by decide +kernel

theorem left36_6Table : tinyAll true 36 left36_6Hard = true := by decide +kernel

def left36_7Hard : List Nat := []

def left36_7Cuts : Marks := [([], []),
  ([], [])]

theorem left36_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 382, byValue 12⟩ .left 14 5 8 3 36 19 14 14 [(0, 14)] left36_7Hard left36_7Cuts 14 16 =
  true := by decide +kernel

theorem left36_7Table : tinyAll true 36 left36_7Hard = true := by decide +kernel

def left37_0Hard : List Nat := [332773, 342706]

def left37_0Cuts : Marks := [([], []),
  ([], [])]

theorem left37_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 381, byValue 12⟩ .left 14 5 8 3 37 19 14 14 [(0, 14)] left37_0Hard left37_0Cuts 0 2 =
  true := by decide +kernel

theorem left37_0Table : tinyAll true 37 left37_0Hard = true := by decide +kernel

def left37_1Hard : List Nat := [1276859, 1495968, 1501974, 2039472]

def left37_1Cuts : Marks := [([], []),
  ([], [])]

theorem left37_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 381, byValue 12⟩ .left 14 5 8 3 37 19 14 14 [(0, 14)] left37_1Hard left37_1Cuts 2 4 =
  true := by decide +kernel

theorem left37_1Table : tinyAll true 37 left37_1Hard = true := by decide +kernel

def left37_2Hard : List Nat := [2779033]

def left37_2Cuts : Marks := [([], []),
  ([], [])]

theorem left37_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 381, byValue 12⟩ .left 14 5 8 3 37 19 14 14 [(0, 14)] left37_2Hard left37_2Cuts 4 6 =
  true := by decide +kernel

theorem left37_2Table : tinyAll true 37 left37_2Hard = true := by decide +kernel

def left37_3Hard : List Nat := [3527837, 4165515]

def left37_3Cuts : Marks := [([], []),
  ([], [])]

theorem left37_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 381, byValue 12⟩ .left 14 5 8 3 37 19 14 14 [(0, 14)] left37_3Hard left37_3Cuts 6 8 =
  true := by decide +kernel

theorem left37_3Table : tinyAll true 37 left37_3Hard = true := by decide +kernel

def left37_4Hard : List Nat := [4505314]

def left37_4Cuts : Marks := [([], []),
  ([], [])]

theorem left37_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 381, byValue 12⟩ .left 14 5 8 3 37 19 14 14 [(0, 14)] left37_4Hard left37_4Cuts 8 10 =
  true := by decide +kernel

theorem left37_4Table : tinyAll true 37 left37_4Hard = true := by decide +kernel

end AsIf.Digamma
