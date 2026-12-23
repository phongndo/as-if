import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades low18, low19, low20, low21. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def low18_0Hard : List Nat := [0, 63110, 91312, 328079, 430223, 432403, 511045]

def low18_0Cuts : Marks := [([(32, .cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) .cell)
  .cell) .cell) .cell) .cell) .cell) .cell) .cell) .cell) .cell)], [])]

theorem low18_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 400, byValue 22⟩ .low 14 5 9 3 18 19 14 14 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0,
  5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] low18_0Hard low18_0Cuts 0 1 = true := by decide +kernel

theorem low18_0Table : lowAll low18_0Hard = true := by decide +kernel

def low18_1Hard : List Nat := [638128, 714993, 791172, 981571]

def low18_1Cuts : Marks := [([], [])]

theorem low18_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 400, byValue 22⟩ .low 14 5 9 3 18 19 14 14 [(0, 14)] low18_1Hard low18_1Cuts 1 2 = true
  := by decide +kernel

theorem low18_1Table : lowAll low18_1Hard = true := by decide +kernel

def low18_2Hard : List Nat := [1087753, 1101441, 1223595, 1372421, 1498063]

def low18_2Cuts : Marks := [([], [])]

theorem low18_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 400, byValue 22⟩ .low 14 5 9 3 18 19 14 14 [(0, 14)] low18_2Hard low18_2Cuts 2 3 = true
  := by decide +kernel

theorem low18_2Table : lowAll low18_2Hard = true := by decide +kernel

def low18_3Hard : List Nat := [1599385, 1669403, 1829551]

def low18_3Cuts : Marks := [([], [])]

theorem low18_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 400, byValue 22⟩ .low 14 5 9 3 18 19 14 14 [(0, 14)] low18_3Hard low18_3Cuts 3 4 = true
  := by decide +kernel

theorem low18_3Table : lowAll low18_3Hard = true := by decide +kernel

def low18_4Hard : List Nat := [2102225, 2153937, 2247927, 2507935, 2583428]

def low18_4Cuts : Marks := [([], [])]

theorem low18_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 400, byValue 22⟩ .low 14 5 9 3 18 19 14 14 [(0, 14)] low18_4Hard low18_4Cuts 4 5 = true
  := by decide +kernel

theorem low18_4Table : lowAll low18_4Hard = true := by decide +kernel

def low18_5Hard : List Nat := [2796204, 2853857, 2954087, 2956350, 3035016]

def low18_5Cuts : Marks := [([], [])]

theorem low18_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 400, byValue 22⟩ .low 14 5 9 3 18 19 14 14 [(0, 14)] low18_5Hard low18_5Cuts 5 6 = true
  := by decide +kernel

theorem low18_5Table : lowAll low18_5Hard = true := by decide +kernel

def low18_6Hard : List Nat := [3275152]

def low18_6Cuts : Marks := [([], [])]

theorem low18_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 400, byValue 22⟩ .low 14 5 9 3 18 19 14 14 [(0, 14)] low18_6Hard low18_6Cuts 6 7 = true
  := by decide +kernel

theorem low18_6Table : lowAll low18_6Hard = true := by decide +kernel

def low18_7Hard : List Nat := [3689107]

def low18_7Cuts : Marks := [([], [])]

theorem low18_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 400, byValue 22⟩ .low 14 5 9 3 18 19 14 14 [(0, 14)] low18_7Hard low18_7Cuts 7 8 = true
  := by decide +kernel

theorem low18_7Table : lowAll low18_7Hard = true := by decide +kernel

def low18_8Hard : List Nat := [4260033, 4341187, 4613936, 4626640]

def low18_8Cuts : Marks := [([], [])]

theorem low18_8Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 400, byValue 22⟩ .low 14 5 9 3 18 19 14 14 [(0, 14)] low18_8Hard low18_8Cuts 8 9 = true
  := by decide +kernel

theorem low18_8Table : lowAll low18_8Hard = true := by decide +kernel

def low18_9Hard : List Nat := [5033168, 5209349, 5225016]

def low18_9Cuts : Marks := [([], [])]

theorem low18_9Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 400, byValue 22⟩ .low 14 5 9 3 18 19 14 14 [(0, 14)] low18_9Hard low18_9Cuts 9 10 = true
  := by decide +kernel

theorem low18_9Table : lowAll low18_9Hard = true := by decide +kernel

def low18_10Hard : List Nat := [5286937, 5299469, 5397797, 5520707]

def low18_10Cuts : Marks := [([], [])]

theorem low18_10Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 400, byValue 22⟩ .low 14 5 9 3 18 19 14 14 [(0, 14)] low18_10Hard low18_10Cuts 10 11 =
  true := by decide +kernel

theorem low18_10Table : lowAll low18_10Hard = true := by decide +kernel

def low18_11Hard : List Nat := [6038493, 6194857, 6200272]

def low18_11Cuts : Marks := [([], [])]

theorem low18_11Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 400, byValue 22⟩ .low 14 5 9 3 18 19 14 14 [(0, 14)] low18_11Hard low18_11Cuts 11 12 =
  true := by decide +kernel

theorem low18_11Table : lowAll low18_11Hard = true := by decide +kernel

def low18_12Hard : List Nat := [6313077, 6370955, 6444147, 6554056, 6655952]

def low18_12Cuts : Marks := [([], [])]

theorem low18_12Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 400, byValue 22⟩ .low 14 5 9 3 18 19 14 14 [(0, 14)] low18_12Hard low18_12Cuts 12 13 =
  true := by decide +kernel

theorem low18_12Table : lowAll low18_12Hard = true := by decide +kernel

def low18_13Hard : List Nat := [7110343, 7228357]

def low18_13Cuts : Marks := [([], [])]

theorem low18_13Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 400, byValue 22⟩ .low 14 5 9 3 18 19 14 14 [(0, 14)] low18_13Hard low18_13Cuts 13 14 =
  true := by decide +kernel

theorem low18_13Table : lowAll low18_13Hard = true := by decide +kernel

def low18_14Hard : List Nat := [7344113, 7350843, 7405327]

def low18_14Cuts : Marks := [([], [])]

theorem low18_14Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 400, byValue 22⟩ .low 14 5 9 3 18 19 14 14 [(0, 14)] low18_14Hard low18_14Cuts 14 15 =
  true := by decide +kernel

theorem low18_14Table : lowAll low18_14Hard = true := by decide +kernel

def low18_15Hard : List Nat := [8139319, 8151778, 8258047, 8388605, 8388607]

def low18_15Cuts : Marks := [([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], [])]

theorem low18_15Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 400, byValue 22⟩ .low 14 5 9 3 18 19 14 14 [(0, 11), (0, 12), (0, 13), (0, 14)]
  low18_15Hard low18_15Cuts 15 16 = true := by decide +kernel

theorem low18_15Table : lowAll low18_15Hard = true := by decide +kernel

def low19_0Hard : List Nat := [0, 63110, 91312, 328079, 430223, 432403, 511045, 714993, 791172, 981571]

def low19_0Cuts : Marks := [([(32, .cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) .cell)
  .cell) .cell) .cell) .cell) .cell) .cell) .cell) .cell) .cell)], []),
  ([], [])]

theorem low19_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 399, byValue 12⟩ .low 14 5 9 3 19 19 14 14 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0,
  5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] low19_0Hard low19_0Cuts 0 2 = true := by decide +kernel

theorem low19_0Table : tinyAll false 19 low19_0Hard = true := by decide +kernel

def low19_1Hard : List Nat := [1087753, 1223595, 1372421, 1599385, 1829551]

def low19_1Cuts : Marks := [([], []),
  ([], [])]

theorem low19_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 399, byValue 12⟩ .low 14 5 9 3 19 19 14 14 [(0, 14)] low19_1Hard low19_1Cuts 2 4 = true
  := by decide +kernel

theorem low19_1Table : tinyAll false 19 low19_1Hard = true := by decide +kernel

def low19_2Hard : List Nat := [2153937, 2247927, 2507935, 2796204, 2853857, 2954087, 3035016]

def low19_2Cuts : Marks := [([], []),
  ([], [])]

theorem low19_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 399, byValue 12⟩ .low 14 5 9 3 19 19 14 14 [(0, 14)] low19_2Hard low19_2Cuts 4 6 = true
  := by decide +kernel

theorem low19_2Table : tinyAll false 19 low19_2Hard = true := by decide +kernel

def low19_3Hard : List Nat := [3689107]

def low19_3Cuts : Marks := [([], []),
  ([], [])]

theorem low19_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 399, byValue 12⟩ .low 14 5 9 3 19 19 14 14 [(0, 14)] low19_3Hard low19_3Cuts 6 8 = true
  := by decide +kernel

theorem low19_3Table : tinyAll false 19 low19_3Hard = true := by decide +kernel

def low19_4Hard : List Nat := [4260033, 4341187]

def low19_4Cuts : Marks := [([], []),
  ([], [])]

theorem low19_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 399, byValue 12⟩ .low 14 5 9 3 19 19 14 14 [(0, 14)] low19_4Hard low19_4Cuts 8 10 = true
  := by decide +kernel

theorem low19_4Table : tinyAll false 19 low19_4Hard = true := by decide +kernel

def low19_5Hard : List Nat := [5286937, 5299469, 5397797, 5520707, 6038493, 6194857]

def low19_5Cuts : Marks := [([], []),
  ([], [])]

theorem low19_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 399, byValue 12⟩ .low 14 5 9 3 19 19 14 14 [(0, 14)] low19_5Hard low19_5Cuts 10 12 = true
  := by decide +kernel

theorem low19_5Table : tinyAll false 19 low19_5Hard = true := by decide +kernel

def low19_6Hard : List Nat := [6313077, 6370955, 6444147, 6554056, 7110343, 7228357]

def low19_6Cuts : Marks := [([], []),
  ([], [])]

theorem low19_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 399, byValue 12⟩ .low 14 5 9 3 19 19 14 14 [(0, 14)] low19_6Hard low19_6Cuts 12 14 = true
  := by decide +kernel

theorem low19_6Table : tinyAll false 19 low19_6Hard = true := by decide +kernel

def low19_7Hard : List Nat := [7344113, 7350843, 7405327, 8139319, 8258047, 8388607]

def low19_7Cuts : Marks := [([], []),
  ([(1, .cols .cell (.cols .cell .cell))], [])]

theorem low19_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 399, byValue 12⟩ .low 14 5 9 3 19 19 14 14 [(0, 12), (0, 13), (0, 14)] low19_7Hard
  low19_7Cuts 14 16 = true := by decide +kernel

theorem low19_7Table : tinyAll false 19 low19_7Hard = true := by decide +kernel

def low20_0Hard : List Nat := [0, 63110, 328079, 430223, 432403, 511045, 714993, 791172, 981571]

def low20_0Cuts : Marks := [([(32, .cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) .cell)
  .cell) .cell) .cell) .cell) .cell) .cell) .cell) .cell) .cell)], []),
  ([], [])]

theorem low20_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 398, byValue 12⟩ .low 14 5 9 3 20 19 14 14 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0,
  5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] low20_0Hard low20_0Cuts 0 2 = true := by decide +kernel

theorem low20_0Table : tinyAll false 20 low20_0Hard = true := by decide +kernel

def low20_1Hard : List Nat := [1087753, 1223595, 1372421, 1599385, 1669403, 1829551]

def low20_1Cuts : Marks := [([], []),
  ([], [])]

theorem low20_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 398, byValue 12⟩ .low 14 5 9 3 20 19 14 14 [(0, 14)] low20_1Hard low20_1Cuts 2 4 = true
  := by decide +kernel

theorem low20_1Table : tinyAll false 20 low20_1Hard = true := by decide +kernel

def low20_2Hard : List Nat := [2153937, 2247927, 2507935, 2853857, 2954087, 2956350]

def low20_2Cuts : Marks := [([], []),
  ([], [])]

theorem low20_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 398, byValue 12⟩ .low 14 5 9 3 20 19 14 14 [(0, 14)] low20_2Hard low20_2Cuts 4 6 = true
  := by decide +kernel

theorem low20_2Table : tinyAll false 20 low20_2Hard = true := by decide +kernel

def low20_3Hard : List Nat := []

def low20_3Cuts : Marks := [([], []),
  ([], [])]

theorem low20_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 398, byValue 12⟩ .low 14 5 9 3 20 19 14 14 [(0, 14)] low20_3Hard low20_3Cuts 6 8 = true
  := by decide +kernel

theorem low20_3Table : tinyAll false 20 low20_3Hard = true := by decide +kernel

def low20_4Hard : List Nat := [4260033]

def low20_4Cuts : Marks := [([], []),
  ([], [])]

theorem low20_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 398, byValue 12⟩ .low 14 5 9 3 20 19 14 14 [(0, 14)] low20_4Hard low20_4Cuts 8 10 = true
  := by decide +kernel

theorem low20_4Table : tinyAll false 20 low20_4Hard = true := by decide +kernel

def low20_5Hard : List Nat := []

def low20_5Cuts : Marks := [([], []),
  ([], [])]

theorem low20_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 398, byValue 12⟩ .low 14 5 9 3 20 19 14 14 [(0, 14)] low20_5Hard low20_5Cuts 10 12 = true
  := by decide +kernel

theorem low20_5Table : tinyAll false 20 low20_5Hard = true := by decide +kernel

def low20_6Hard : List Nat := [6554056]

def low20_6Cuts : Marks := [([], []),
  ([], [])]

theorem low20_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 398, byValue 12⟩ .low 14 5 9 3 20 19 14 14 [(0, 14)] low20_6Hard low20_6Cuts 12 14 = true
  := by decide +kernel

theorem low20_6Table : tinyAll false 20 low20_6Hard = true := by decide +kernel

def low20_7Hard : List Nat := [8151778]

def low20_7Cuts : Marks := [([], []),
  ([], [])]

theorem low20_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 398, byValue 12⟩ .low 14 5 9 3 20 19 14 14 [(0, 14)] low20_7Hard low20_7Cuts 14 16 = true
  := by decide +kernel

theorem low20_7Table : tinyAll false 20 low20_7Hard = true := by decide +kernel

def low21_0Hard : List Nat := [63110, 263189, 328079, 430223, 432403, 487911, 511045, 714993, 791172]

def low21_0Cuts : Marks := [([(32, .cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) .cell)
  .cell) .cell) .cell) .cell) .cell) .cell) .cell) .cell) .cell)], []),
  ([], [])]

theorem low21_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 397, byValue 12⟩ .low 14 5 9 3 21 19 14 14 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0,
  5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] low21_0Hard low21_0Cuts 0 2 = true := by decide +kernel

theorem low21_0Table : tinyAll false 21 low21_0Hard = true := by decide +kernel

def low21_1Hard : List Nat := [1223595, 1372421, 1669403]

def low21_1Cuts : Marks := [([], []),
  ([], [])]

theorem low21_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 397, byValue 12⟩ .low 14 5 9 3 21 19 14 14 [(0, 14)] low21_1Hard low21_1Cuts 2 4 = true
  := by decide +kernel

theorem low21_1Table : tinyAll false 21 low21_1Hard = true := by decide +kernel

def low21_2Hard : List Nat := [2956350]

def low21_2Cuts : Marks := [([(11, .cols .cell .cell)], []),
  ([], [])]

theorem low21_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 397, byValue 12⟩ .low 14 5 9 3 21 19 14 14 [(0, 13), (0, 14)] low21_2Hard low21_2Cuts 4 6
  = true := by decide +kernel

theorem low21_2Table : tinyAll false 21 low21_2Hard = true := by decide +kernel

def low21_3Hard : List Nat := []

def low21_3Cuts : Marks := [([], []),
  ([], [])]

theorem low21_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 397, byValue 12⟩ .low 14 5 9 3 21 19 14 14 [(0, 14)] low21_3Hard low21_3Cuts 6 8 = true
  := by decide +kernel

theorem low21_3Table : tinyAll false 21 low21_3Hard = true := by decide +kernel

end AsIf.Digamma
