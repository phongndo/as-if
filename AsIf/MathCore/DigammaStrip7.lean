import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades left19, left20, left21, left22, left23, left24, left25, left26, left27, left28. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def left19_4Hard : List Nat := [4260033, 4341187, 4613936, 4626640, 5033168, 5209349, 5225016]

def left19_4Cuts : Marks := [([], []),
  ([], [])]

theorem left19_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 399, byValue 12⟩ .left 14 5 8 3 19 19 14 14 [(0, 14)] left19_4Hard left19_4Cuts 8 10 =
  true := by decide +kernel

theorem left19_4Table : tinyAll true 19 left19_4Hard = true := by decide +kernel

def left19_5Hard : List Nat := [5286937, 5299469, 5397797, 5520707, 6038493, 6194857, 6200272]

def left19_5Cuts : Marks := [([], []),
  ([], [])]

theorem left19_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 399, byValue 12⟩ .left 14 5 8 3 19 19 14 14 [(0, 14)] left19_5Hard left19_5Cuts 10 12 =
  true := by decide +kernel

theorem left19_5Table : tinyAll true 19 left19_5Hard = true := by decide +kernel

def left19_6Hard : List Nat := [6313077, 6370955, 6444147, 6655952, 7110343, 7228357]

def left19_6Cuts : Marks := [([], []),
  ([], [])]

theorem left19_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 399, byValue 12⟩ .left 14 5 8 3 19 19 14 14 [(0, 14)] left19_6Hard left19_6Cuts 12 14 =
  true := by decide +kernel

theorem left19_6Table : tinyAll true 19 left19_6Hard = true := by decide +kernel

def left19_7Hard : List Nat := [7344113, 7350843, 7405327, 8139319, 8258047, 8388605, 8388607]

def left19_7Cuts : Marks := [([], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell))), (3, .cols .cell .cell)], [])]

theorem left19_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 399, byValue 12⟩ .left 14 5 8 3 19 19 14 14 [(0, 11), (0, 12), (0, 13), (0, 14)]
  left19_7Hard left19_7Cuts 14 16 = true := by decide +kernel

theorem left19_7Table : tinyAll true 19 left19_7Hard = true := by decide +kernel

def left20_0Hard : List Nat := [0, 91312, 432403, 511045, 638128, 791172, 981571]

def left20_0Cuts : Marks := [([(32, .cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) .cell)
  .cell) .cell) .cell) .cell) .cell) .cell) .cell) .cell) .cell)], []),
  ([], [])]

theorem left20_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 398, byValue 12⟩ .left 14 5 8 3 20 19 14 14 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0,
  5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] left20_0Hard left20_0Cuts 0 2 = true := by decide +kernel

theorem left20_0Table : tinyAll true 20 left20_0Hard = true := by decide +kernel

def left20_1Hard : List Nat := [1087753, 1101441, 1223595, 1372421, 1498063, 1599385, 1829551]

def left20_1Cuts : Marks := [([], []),
  ([], [])]

theorem left20_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 398, byValue 12⟩ .left 14 5 8 3 20 19 14 14 [(0, 14)] left20_1Hard left20_1Cuts 2 4 =
  true := by decide +kernel

theorem left20_1Table : tinyAll true 20 left20_1Hard = true := by decide +kernel

def left20_2Hard : List Nat := [2102225, 2153937, 2247927, 2507935, 2583428, 2796204, 2828210, 2853857, 2954087, 2985833, 3035016]

def left20_2Cuts : Marks := [([], []),
  ([], [])]

theorem left20_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 398, byValue 12⟩ .left 14 5 8 3 20 19 14 14 [(0, 14)] left20_2Hard left20_2Cuts 4 6 =
  true := by decide +kernel

theorem left20_2Table : tinyAll true 20 left20_2Hard = true := by decide +kernel

def left20_3Hard : List Nat := [3275152, 3689107]

def left20_3Cuts : Marks := [([], []),
  ([], [])]

theorem left20_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 398, byValue 12⟩ .left 14 5 8 3 20 19 14 14 [(0, 14)] left20_3Hard left20_3Cuts 6 8 =
  true := by decide +kernel

theorem left20_3Table : tinyAll true 20 left20_3Hard = true := by decide +kernel

def left20_4Hard : List Nat := [4341187, 4613936, 4626640, 5033168, 5209349, 5225016]

def left20_4Cuts : Marks := [([], []),
  ([], [])]

theorem left20_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 398, byValue 12⟩ .left 14 5 8 3 20 19 14 14 [(0, 14)] left20_4Hard left20_4Cuts 8 10 =
  true := by decide +kernel

theorem left20_4Table : tinyAll true 20 left20_4Hard = true := by decide +kernel

def left20_5Hard : List Nat := [6200272]

def left20_5Cuts : Marks := [([], []),
  ([], [])]

theorem left20_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 398, byValue 12⟩ .left 14 5 8 3 20 19 14 14 [(0, 14)] left20_5Hard left20_5Cuts 10 12 =
  true := by decide +kernel

theorem left20_5Table : tinyAll true 20 left20_5Hard = true := by decide +kernel

def left20_6Hard : List Nat := [6655952]

def left20_6Cuts : Marks := [([], []),
  ([], [])]

theorem left20_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 398, byValue 12⟩ .left 14 5 8 3 20 19 14 14 [(0, 14)] left20_6Hard left20_6Cuts 12 14 =
  true := by decide +kernel

theorem left20_6Table : tinyAll true 20 left20_6Hard = true := by decide +kernel

def left20_7Hard : List Nat := [8340734, 8388603, 8388605]

def left20_7Cuts : Marks := [([], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], [])]

theorem left20_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 398, byValue 12⟩ .left 14 5 8 3 20 19 14 14 [(0, 11), (0, 12), (0, 13), (0, 14)]
  left20_7Hard left20_7Cuts 14 16 = true := by decide +kernel

theorem left20_7Table : tinyAll true 20 left20_7Hard = true := by decide +kernel

def left21_0Hard : List Nat := [91312, 432403, 511045, 638128, 981571]

def left21_0Cuts : Marks := [([(32, .cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) .cell)
  .cell) .cell) .cell) .cell) .cell) .cell) .cell) .cell) .cell)], []),
  ([], [])]

theorem left21_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 397, byValue 12⟩ .left 14 5 8 3 21 19 14 14 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0,
  5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] left21_0Hard left21_0Cuts 0 2 = true := by decide +kernel

theorem left21_0Table : tinyAll true 21 left21_0Hard = true := by decide +kernel

def left21_1Hard : List Nat := [1101441, 1498063]

def left21_1Cuts : Marks := [([], []),
  ([], [])]

theorem left21_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 397, byValue 12⟩ .left 14 5 8 3 21 19 14 14 [(0, 14)] left21_1Hard left21_1Cuts 2 4 =
  true := by decide +kernel

theorem left21_1Table : tinyAll true 21 left21_1Hard = true := by decide +kernel

def left21_2Hard : List Nat := [2102225, 2583428, 2828210, 2985833]

def left21_2Cuts : Marks := [([], []),
  ([], [])]

theorem left21_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 397, byValue 12⟩ .left 14 5 8 3 21 19 14 14 [(0, 14)] left21_2Hard left21_2Cuts 4 6 =
  true := by decide +kernel

theorem left21_2Table : tinyAll true 21 left21_2Hard = true := by decide +kernel

def left21_3Hard : List Nat := [3242289, 3275152]

def left21_3Cuts : Marks := [([], []),
  ([], [])]

theorem left21_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 397, byValue 12⟩ .left 14 5 8 3 21 19 14 14 [(0, 14)] left21_3Hard left21_3Cuts 6 8 =
  true := by decide +kernel

theorem left21_3Table : tinyAll true 21 left21_3Hard = true := by decide +kernel

def left21_4Hard : List Nat := [4613936, 4626640]

def left21_4Cuts : Marks := [([], []),
  ([], [])]

theorem left21_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 397, byValue 12⟩ .left 14 5 8 3 21 19 14 14 [(0, 14)] left21_4Hard left21_4Cuts 8 10 =
  true := by decide +kernel

theorem left21_4Table : tinyAll true 21 left21_4Hard = true := by decide +kernel

def left21_5Hard : List Nat := []

def left21_5Cuts : Marks := [([], []),
  ([], [])]

theorem left21_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 397, byValue 12⟩ .left 14 5 8 3 21 19 14 14 [(0, 14)] left21_5Hard left21_5Cuts 10 12 =
  true := by decide +kernel

theorem left21_5Table : tinyAll true 21 left21_5Hard = true := by decide +kernel

def left21_6Hard : List Nat := [6863412]

def left21_6Cuts : Marks := [([], []),
  ([], [])]

theorem left21_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 397, byValue 12⟩ .left 14 5 8 3 21 19 14 14 [(0, 14)] left21_6Hard left21_6Cuts 12 14 =
  true := by decide +kernel

theorem left21_6Table : tinyAll true 21 left21_6Hard = true := by decide +kernel

def left21_7Hard : List Nat := [8388601, 8388603]

def left21_7Cuts : Marks := [([], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], [])]

theorem left21_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 397, byValue 12⟩ .left 14 5 8 3 21 19 14 14 [(0, 11), (0, 12), (0, 13), (0, 14)]
  left21_7Hard left21_7Cuts 14 16 = true := by decide +kernel

theorem left21_7Table : tinyAll true 21 left21_7Hard = true := by decide +kernel

def left22_0Hard : List Nat := [74239, 91312, 638128]

def left22_0Cuts : Marks := [([(32, .cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) .cell) .cell)
  .cell) .cell) .cell) .cell) .cell) .cell) .cell)], []),
  ([], [])]

theorem left22_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 396, byValue 12⟩ .left 14 5 8 3 22 19 14 14 [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0,
  6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] left22_0Hard left22_0Cuts 0 2 = true := by decide +kernel

theorem left22_0Table : tinyAll true 22 left22_0Hard = true := by decide +kernel

def left22_1Hard : List Nat := []

def left22_1Cuts : Marks := [([], []),
  ([], [])]

theorem left22_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 396, byValue 12⟩ .left 14 5 8 3 22 19 14 14 [(0, 14)] left22_1Hard left22_1Cuts 2 4 =
  true := by decide +kernel

theorem left22_1Table : tinyAll true 22 left22_1Hard = true := by decide +kernel

def left22_2Hard : List Nat := []

def left22_2Cuts : Marks := [([], []),
  ([], [])]

theorem left22_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 396, byValue 12⟩ .left 14 5 8 3 22 19 14 14 [(0, 14)] left22_2Hard left22_2Cuts 4 6 =
  true := by decide +kernel

theorem left22_2Table : tinyAll true 22 left22_2Hard = true := by decide +kernel

def left22_3Hard : List Nat := [3350708, 3724074]

def left22_3Cuts : Marks := [([], []),
  ([], [])]

theorem left22_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 396, byValue 12⟩ .left 14 5 8 3 22 19 14 14 [(0, 14)] left22_3Hard left22_3Cuts 6 8 =
  true := by decide +kernel

theorem left22_3Table : tinyAll true 22 left22_3Hard = true := by decide +kernel

def left22_4Hard : List Nat := []

def left22_4Cuts : Marks := [([], []),
  ([], [])]

theorem left22_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 396, byValue 12⟩ .left 14 5 8 3 22 19 14 14 [(0, 14)] left22_4Hard left22_4Cuts 8 10 =
  true := by decide +kernel

theorem left22_4Table : tinyAll true 22 left22_4Hard = true := by decide +kernel

def left22_5Hard : List Nat := []

def left22_5Cuts : Marks := [([], []),
  ([], [])]

theorem left22_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 396, byValue 12⟩ .left 14 5 8 3 22 19 14 14 [(0, 14)] left22_5Hard left22_5Cuts 10 12 =
  true := by decide +kernel

theorem left22_5Table : tinyAll true 22 left22_5Hard = true := by decide +kernel

def left22_6Hard : List Nat := [6524480, 7103418]

def left22_6Cuts : Marks := [([], []),
  ([], [])]

theorem left22_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 396, byValue 12⟩ .left 14 5 8 3 22 19 14 14 [(0, 14)] left22_6Hard left22_6Cuts 12 14 =
  true := by decide +kernel

theorem left22_6Table : tinyAll true 22 left22_6Hard = true := by decide +kernel

def left22_7Hard : List Nat := [8388599]

def left22_7Cuts : Marks := [([], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], [])]

theorem left22_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 396, byValue 12⟩ .left 14 5 8 3 22 19 14 14 [(0, 11), (0, 12), (0, 13), (0, 14)]
  left22_7Hard left22_7Cuts 14 16 = true := by decide +kernel

theorem left22_7Table : tinyAll true 22 left22_7Hard = true := by decide +kernel

def left23_0Hard : List Nat := [276273, 288975, 361300, 756435]

def left23_0Cuts : Marks := [([(32, .cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) .cell) .cell) .cell)
  .cell) .cell) .cell) .cell) .cell)], []),
  ([], [])]

theorem left23_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 395, byValue 12⟩ .left 14 5 8 3 23 19 14 14 [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0,
  7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] left23_0Hard left23_0Cuts 0 2 = true := by decide +kernel

theorem left23_0Table : tinyAll true 23 left23_0Hard = true := by decide +kernel

def left23_1Hard : List Nat := [1939491]

def left23_1Cuts : Marks := [([], []),
  ([], [])]

theorem left23_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 395, byValue 12⟩ .left 14 5 8 3 23 19 14 14 [(0, 14)] left23_1Hard left23_1Cuts 2 4 =
  true := by decide +kernel

theorem left23_1Table : tinyAll true 23 left23_1Hard = true := by decide +kernel

def left23_2Hard : List Nat := [2142306, 2796196]

def left23_2Cuts : Marks := [([], []),
  ([], [])]

theorem left23_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 395, byValue 12⟩ .left 14 5 8 3 23 19 14 14 [(0, 14)] left23_2Hard left23_2Cuts 4 6 =
  true := by decide +kernel

theorem left23_2Table : tinyAll true 23 left23_2Hard = true := by decide +kernel

def left23_3Hard : List Nat := [3570015, 3701489, 4105194]

def left23_3Cuts : Marks := [([], []),
  ([], [])]

theorem left23_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 395, byValue 12⟩ .left 14 5 8 3 23 19 14 14 [(0, 14)] left23_3Hard left23_3Cuts 6 8 =
  true := by decide +kernel

theorem left23_3Table : tinyAll true 23 left23_3Hard = true := by decide +kernel

def left23_4Hard : List Nat := [4624836]

def left23_4Cuts : Marks := [([], []),
  ([], [])]

theorem left23_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 395, byValue 12⟩ .left 14 5 8 3 23 19 14 14 [(0, 14)] left23_4Hard left23_4Cuts 8 10 =
  true := by decide +kernel

theorem left23_4Table : tinyAll true 23 left23_4Hard = true := by decide +kernel

def left23_5Hard : List Nat := []

def left23_5Cuts : Marks := [([], []),
  ([], [])]

theorem left23_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 395, byValue 12⟩ .left 14 5 8 3 23 19 14 14 [(0, 14)] left23_5Hard left23_5Cuts 10 12 =
  true := by decide +kernel

theorem left23_5Table : tinyAll true 23 left23_5Hard = true := by decide +kernel

def left23_6Hard : List Nat := [6591415]

def left23_6Cuts : Marks := [([], []),
  ([], [])]

theorem left23_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 395, byValue 12⟩ .left 14 5 8 3 23 19 14 14 [(0, 14)] left23_6Hard left23_6Cuts 12 14 =
  true := by decide +kernel

theorem left23_6Table : tinyAll true 23 left23_6Hard = true := by decide +kernel

def left23_7Hard : List Nat := [7618441]

def left23_7Cuts : Marks := [([], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], [])]

theorem left23_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 395, byValue 12⟩ .left 14 5 8 3 23 19 14 14 [(0, 11), (0, 12), (0, 13), (0, 14)]
  left23_7Hard left23_7Cuts 14 16 = true := by decide +kernel

theorem left23_7Table : tinyAll true 23 left23_7Hard = true := by decide +kernel

def left24_0Hard : List Nat := [414693]

def left24_0Cuts : Marks := [([(32, .cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) .cell) .cell) .cell)
  .cell) .cell) .cell) .cell) .cell)], []),
  ([], [])]

theorem left24_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 394, byValue 12⟩ .left 14 5 8 3 24 19 14 14 [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0,
  7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] left24_0Hard left24_0Cuts 0 2 = true := by decide +kernel

theorem left24_0Table : tinyAll true 24 left24_0Hard = true := by decide +kernel

def left24_1Hard : List Nat := [2008200]

def left24_1Cuts : Marks := [([], []),
  ([], [])]

theorem left24_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 394, byValue 12⟩ .left 14 5 8 3 24 19 14 14 [(0, 14)] left24_1Hard left24_1Cuts 2 4 =
  true := by decide +kernel

theorem left24_1Table : tinyAll true 24 left24_1Hard = true := by decide +kernel

def left24_2Hard : List Nat := [2355228, 2558859, 2624086, 2695234, 2796212]

def left24_2Cuts : Marks := [([], []),
  ([], [])]

theorem left24_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 394, byValue 12⟩ .left 14 5 8 3 24 19 14 14 [(0, 14)] left24_2Hard left24_2Cuts 4 6 =
  true := by decide +kernel

theorem left24_2Table : tinyAll true 24 left24_2Hard = true := by decide +kernel

def left24_3Hard : List Nat := []

def left24_3Cuts : Marks := [([(3, .cols .cell .cell)], []),
  ([], [])]

theorem left24_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 394, byValue 12⟩ .left 14 5 8 3 24 19 14 14 [(0, 13), (0, 14)] left24_3Hard left24_3Cuts
  6 8 = true := by decide +kernel

theorem left24_3Table : tinyAll true 24 left24_3Hard = true := by decide +kernel

def left24_4Hard : List Nat := [4558701]

def left24_4Cuts : Marks := [([], []),
  ([], [])]

theorem left24_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 394, byValue 12⟩ .left 14 5 8 3 24 19 14 14 [(0, 14)] left24_4Hard left24_4Cuts 8 10 =
  true := by decide +kernel

theorem left24_4Table : tinyAll true 24 left24_4Hard = true := by decide +kernel

def left24_5Hard : List Nat := [5889523]

def left24_5Cuts : Marks := [([], []),
  ([], [])]

theorem left24_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 394, byValue 12⟩ .left 14 5 8 3 24 19 14 14 [(0, 14)] left24_5Hard left24_5Cuts 10 12 =
  true := by decide +kernel

theorem left24_5Table : tinyAll true 24 left24_5Hard = true := by decide +kernel

def left24_6Hard : List Nat := [7283075]

def left24_6Cuts : Marks := [([], []),
  ([], [])]

theorem left24_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 394, byValue 12⟩ .left 14 5 8 3 24 19 14 14 [(0, 14)] left24_6Hard left24_6Cuts 12 14 =
  true := by decide +kernel

theorem left24_6Table : tinyAll true 24 left24_6Hard = true := by decide +kernel

def left24_7Hard : List Nat := [8388591]

def left24_7Cuts : Marks := [([], []),
  ([], [])]

theorem left24_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 394, byValue 12⟩ .left 14 5 8 3 24 19 14 14 [(0, 14)] left24_7Hard left24_7Cuts 14 16 =
  true := by decide +kernel

theorem left24_7Table : tinyAll true 24 left24_7Hard = true := by decide +kernel

def left25_0Hard : List Nat := [615531]

def left25_0Cuts : Marks := [([(32, .cols (.cols (.cols .cell .cell) .cell) .cell)], []),
  ([], [])]

theorem left25_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 393, byValue 12⟩ .left 14 5 8 3 25 19 14 14 [(0, 11), (0, 12), (0, 13), (0, 14)]
  left25_0Hard left25_0Cuts 0 2 = true := by decide +kernel

theorem left25_0Table : tinyAll true 25 left25_0Hard = true := by decide +kernel

def left25_1Hard : List Nat := [1677733, 1924149, 1942058, 1960441]

def left25_1Cuts : Marks := [([], []),
  ([], [])]

theorem left25_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 393, byValue 12⟩ .left 14 5 8 3 25 19 14 14 [(0, 14)] left25_1Hard left25_1Cuts 2 4 =
  true := by decide +kernel

theorem left25_1Table : tinyAll true 25 left25_1Hard = true := by decide +kernel

def left25_2Hard : List Nat := [2642036, 2952524]

def left25_2Cuts : Marks := [([], []),
  ([], [])]

theorem left25_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 393, byValue 12⟩ .left 14 5 8 3 25 19 14 14 [(0, 14)] left25_2Hard left25_2Cuts 4 6 =
  true := by decide +kernel

theorem left25_2Table : tinyAll true 25 left25_2Hard = true := by decide +kernel

def left25_3Hard : List Nat := [3475731, 3861761]

def left25_3Cuts : Marks := [([], []),
  ([], [])]

theorem left25_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 393, byValue 12⟩ .left 14 5 8 3 25 19 14 14 [(0, 14)] left25_3Hard left25_3Cuts 6 8 =
  true := by decide +kernel

theorem left25_3Table : tinyAll true 25 left25_3Hard = true := by decide +kernel

def left25_4Hard : List Nat := [4692275, 5093936]

def left25_4Cuts : Marks := [([], []),
  ([], [])]

theorem left25_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 393, byValue 12⟩ .left 14 5 8 3 25 19 14 14 [(0, 14)] left25_4Hard left25_4Cuts 8 10 =
  true := by decide +kernel

theorem left25_4Table : tinyAll true 25 left25_4Hard = true := by decide +kernel

def left25_5Hard : List Nat := [5762749]

def left25_5Cuts : Marks := [([], []),
  ([], [])]

theorem left25_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 393, byValue 12⟩ .left 14 5 8 3 25 19 14 14 [(0, 14)] left25_5Hard left25_5Cuts 10 12 =
  true := by decide +kernel

theorem left25_5Table : tinyAll true 25 left25_5Hard = true := by decide +kernel

def left25_6Hard : List Nat := [7091020]

def left25_6Cuts : Marks := [([], []),
  ([], [])]

theorem left25_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 393, byValue 12⟩ .left 14 5 8 3 25 19 14 14 [(0, 14)] left25_6Hard left25_6Cuts 12 14 =
  true := by decide +kernel

theorem left25_6Table : tinyAll true 25 left25_6Hard = true := by decide +kernel

def left25_7Hard : List Nat := [8267746]

def left25_7Cuts : Marks := [([], []),
  ([], [])]

theorem left25_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 393, byValue 12⟩ .left 14 5 8 3 25 19 14 14 [(0, 14)] left25_7Hard left25_7Cuts 14 16 =
  true := by decide +kernel

theorem left25_7Table : tinyAll true 25 left25_7Hard = true := by decide +kernel

def left26_0Hard : List Nat := [256601, 513893]

def left26_0Cuts : Marks := [([(32, .cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) .cell) .cell) .cell) .cell)
  .cell) .cell) .cell)], []),
  ([], [])]

theorem left26_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 392, byValue 12⟩ .left 14 5 8 3 26 19 14 14 [(0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0,
  8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] left26_0Hard left26_0Cuts 0 2 = true := by decide +kernel

theorem left26_0Table : tinyAll true 26 left26_0Hard = true := by decide +kernel

def left26_1Hard : List Nat := [1242469, 2040489]

def left26_1Cuts : Marks := [([], []),
  ([], [])]

theorem left26_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 392, byValue 12⟩ .left 14 5 8 3 26 19 14 14 [(0, 14)] left26_1Hard left26_1Cuts 2 4 =
  true := by decide +kernel

theorem left26_1Table : tinyAll true 26 left26_1Hard = true := by decide +kernel

def left26_2Hard : List Nat := [2621038, 2658918]

def left26_2Cuts : Marks := [([], []),
  ([], [])]

theorem left26_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 392, byValue 12⟩ .left 14 5 8 3 26 19 14 14 [(0, 14)] left26_2Hard left26_2Cuts 4 6 =
  true := by decide +kernel

theorem left26_2Table : tinyAll true 26 left26_2Hard = true := by decide +kernel

def left26_3Hard : List Nat := [3419684, 3595097, 3881845]

def left26_3Cuts : Marks := [([], []),
  ([], [])]

theorem left26_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 392, byValue 12⟩ .left 14 5 8 3 26 19 14 14 [(0, 14)] left26_3Hard left26_3Cuts 6 8 =
  true := by decide +kernel

theorem left26_3Table : tinyAll true 26 left26_3Hard = true := by decide +kernel

def left26_4Hard : List Nat := []

def left26_4Cuts : Marks := [([], []),
  ([], [])]

theorem left26_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 392, byValue 12⟩ .left 14 5 8 3 26 19 14 14 [(0, 14)] left26_4Hard left26_4Cuts 8 10 =
  true := by decide +kernel

theorem left26_4Table : tinyAll true 26 left26_4Hard = true := by decide +kernel

def left26_5Hard : List Nat := [5626734]

def left26_5Cuts : Marks := [([], []),
  ([], [])]

theorem left26_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 392, byValue 12⟩ .left 14 5 8 3 26 19 14 14 [(0, 14)] left26_5Hard left26_5Cuts 10 12 =
  true := by decide +kernel

theorem left26_5Table : tinyAll true 26 left26_5Hard = true := by decide +kernel

def left26_6Hard : List Nat := [6779344]

def left26_6Cuts : Marks := [([], []),
  ([], [])]

theorem left26_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 392, byValue 12⟩ .left 14 5 8 3 26 19 14 14 [(0, 14)] left26_6Hard left26_6Cuts 12 14 =
  true := by decide +kernel

theorem left26_6Table : tinyAll true 26 left26_6Hard = true := by decide +kernel

def left26_7Hard : List Nat := []

def left26_7Cuts : Marks := [([], []),
  ([], [])]

theorem left26_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 392, byValue 12⟩ .left 14 5 8 3 26 19 14 14 [(0, 14)] left26_7Hard left26_7Cuts 14 16 =
  true := by decide +kernel

theorem left26_7Table : tinyAll true 26 left26_7Hard = true := by decide +kernel

def left27_0Hard : List Nat := []

def left27_0Cuts : Marks := [([(3, .cols .cell .cell)], []),
  ([], [])]

theorem left27_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 391, byValue 12⟩ .left 14 5 8 3 27 19 14 14 [(0, 13), (0, 14)] left27_0Hard left27_0Cuts
  0 2 = true := by decide +kernel

theorem left27_0Table : tinyAll true 27 left27_0Hard = true := by decide +kernel

def left27_1Hard : List Nat := [1474788, 1608286]

def left27_1Cuts : Marks := [([], []),
  ([], [])]

theorem left27_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 391, byValue 12⟩ .left 14 5 8 3 27 19 14 14 [(0, 14)] left27_1Hard left27_1Cuts 2 4 =
  true := by decide +kernel

theorem left27_1Table : tinyAll true 27 left27_1Hard = true := by decide +kernel

def left27_2Hard : List Nat := [2186841]

def left27_2Cuts : Marks := [([], []),
  ([], [])]

theorem left27_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 391, byValue 12⟩ .left 14 5 8 3 27 19 14 14 [(0, 14)] left27_2Hard left27_2Cuts 4 6 =
  true := by decide +kernel

theorem left27_2Table : tinyAll true 27 left27_2Hard = true := by decide +kernel

def left27_3Hard : List Nat := [3595147, 3945867, 3990772, 4061572]

def left27_3Cuts : Marks := [([], []),
  ([], [])]

theorem left27_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 391, byValue 12⟩ .left 14 5 8 3 27 19 14 14 [(0, 14)] left27_3Hard left27_3Cuts 6 8 =
  true := by decide +kernel

theorem left27_3Table : tinyAll true 27 left27_3Hard = true := by decide +kernel

def left27_4Hard : List Nat := [5021985, 5036274]

def left27_4Cuts : Marks := [([], []),
  ([], [])]

theorem left27_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 391, byValue 12⟩ .left 14 5 8 3 27 19 14 14 [(0, 14)] left27_4Hard left27_4Cuts 8 10 =
  true := by decide +kernel

theorem left27_4Table : tinyAll true 27 left27_4Hard = true := by decide +kernel

def left27_5Hard : List Nat := [5684421]

def left27_5Cuts : Marks := [([], []),
  ([], [])]

theorem left27_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 391, byValue 12⟩ .left 14 5 8 3 27 19 14 14 [(0, 14)] left27_5Hard left27_5Cuts 10 12 =
  true := by decide +kernel

theorem left27_5Table : tinyAll true 27 left27_5Hard = true := by decide +kernel

def left27_6Hard : List Nat := [7324475]

def left27_6Cuts : Marks := [([], []),
  ([], [])]

theorem left27_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 391, byValue 12⟩ .left 14 5 8 3 27 19 14 14 [(0, 14)] left27_6Hard left27_6Cuts 12 14 =
  true := by decide +kernel

theorem left27_6Table : tinyAll true 27 left27_6Hard = true := by decide +kernel

def left27_7Hard : List Nat := [8142565, 8367338]

def left27_7Cuts : Marks := [([], []),
  ([], [])]

theorem left27_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 391, byValue 12⟩ .left 14 5 8 3 27 19 14 14 [(0, 14)] left27_7Hard left27_7Cuts 14 16 =
  true := by decide +kernel

theorem left27_7Table : tinyAll true 27 left27_7Hard = true := by decide +kernel

def left28_0Hard : List Nat := [310200, 856135]

def left28_0Cuts : Marks := [([], []),
  ([], [])]

theorem left28_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 390, byValue 12⟩ .left 14 5 8 3 28 19 14 14 [(0, 14)] left28_0Hard left28_0Cuts 0 2 =
  true := by decide +kernel

theorem left28_0Table : tinyAll true 28 left28_0Hard = true := by decide +kernel

def left28_1Hard : List Nat := [1413931, 1717012, 2009754]

def left28_1Cuts : Marks := [([], []),
  ([], [])]

theorem left28_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 390, byValue 12⟩ .left 14 5 8 3 28 19 14 14 [(0, 14)] left28_1Hard left28_1Cuts 2 4 =
  true := by decide +kernel

theorem left28_1Table : tinyAll true 28 left28_1Hard = true := by decide +kernel

def left28_2Hard : List Nat := [2140438, 2812292, 2900529]

def left28_2Cuts : Marks := [([], []),
  ([], [])]

theorem left28_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 390, byValue 12⟩ .left 14 5 8 3 28 19 14 14 [(0, 14)] left28_2Hard left28_2Cuts 4 6 =
  true := by decide +kernel

theorem left28_2Table : tinyAll true 28 left28_2Hard = true := by decide +kernel

def left28_3Hard : List Nat := [3937022]

def left28_3Cuts : Marks := [([], []),
  ([], [])]

theorem left28_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 390, byValue 12⟩ .left 14 5 8 3 28 19 14 14 [(0, 14)] left28_3Hard left28_3Cuts 6 8 =
  true := by decide +kernel

theorem left28_3Table : tinyAll true 28 left28_3Hard = true := by decide +kernel

end AsIf.Digamma
