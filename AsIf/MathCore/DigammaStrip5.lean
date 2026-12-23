import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades low48, low49, low50, low51, low52, low53, low54, low55, low56. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def low48_2Hard : List Nat := []

def low48_2Cuts : Marks := [([], []),
  ([], [])]

theorem low48_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 370, byValue 12⟩ .low 14 5 9 3 48 19 14 14 [(0, 14)] low48_2Hard low48_2Cuts 4 6 = true
  := by decide +kernel

theorem low48_2Table : hardAll false 48 0 low48_2Hard = true := by decide +kernel

theorem low48_2Codes : codes false 48 0 low48_2Cuts = true := by decide +kernel

def low48_3Hard : List Nat := []

def low48_3Cuts : Marks := [([], [(3175913, 3342447288, 30)]),
  ([], [])]

theorem low48_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 370, byValue 12⟩ .low 14 5 9 3 48 19 14 14 [(0, 14)] low48_3Hard low48_3Cuts 6 8 = true
  := by decide +kernel

theorem low48_3Table : hardAll false 48 0 low48_3Hard = true := by decide +kernel

theorem low48_3Codes : codes false 48 0 low48_3Cuts = true := by decide +kernel

def low48_4Hard : List Nat := []

def low48_4Cuts : Marks := [([], [(4524285, 3341176513, 11)]),
  ([], [])]

theorem low48_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 370, byValue 12⟩ .low 14 5 9 3 48 19 14 14 [(0, 14)] low48_4Hard low48_4Cuts 8 10 = true
  := by decide +kernel

theorem low48_4Table : hardAll false 48 0 low48_4Hard = true := by decide +kernel

theorem low48_4Codes : codes false 48 0 low48_4Cuts = true := by decide +kernel

def low48_5Hard : List Nat := []

def low48_5Cuts : Marks := [([], [(5570556, 3340359610, 12)]),
  ([], [])]

theorem low48_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 370, byValue 12⟩ .low 14 5 9 3 48 19 14 14 [(0, 14)] low48_5Hard low48_5Cuts 10 12 = true
  := by decide +kernel

theorem low48_5Table : hardAll false 48 0 low48_5Hard = true := by decide +kernel

theorem low48_5Codes : codes false 48 0 low48_5Cuts = true := by decide +kernel

def low48_6Hard : List Nat := []

def low48_6Cuts : Marks := [([], [(6712469, 3339597222, 6)]),
  ([], [])]

theorem low48_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 370, byValue 12⟩ .low 14 5 9 3 48 19 14 14 [(0, 14)] low48_6Hard low48_6Cuts 12 14 = true
  := by decide +kernel

theorem low48_6Table : hardAll false 48 0 low48_6Hard = true := by decide +kernel

theorem low48_6Codes : codes false 48 0 low48_6Cuts = true := by decide +kernel

def low48_7Hard : List Nat := []

def low48_7Cuts : Marks := [([], []),
  ([], [])]

theorem low48_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 370, byValue 12⟩ .low 14 5 9 3 48 19 14 14 [(0, 14)] low48_7Hard low48_7Cuts 14 16 = true
  := by decide +kernel

theorem low48_7Table : hardAll false 48 0 low48_7Hard = true := by decide +kernel

theorem low48_7Codes : codes false 48 0 low48_7Cuts = true := by decide +kernel

def low49_0Hard : List Nat := []

def low49_0Cuts : Marks := [([], [(53969, 3338559032, 28), (376133, 3337946296, 9)]),
  ([], [])]

theorem low49_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 369, byValue 12⟩ .low 14 5 9 3 49 19 14 14 [(0, 14)] low49_0Hard low49_0Cuts 0 2 = true
  := by decide +kernel

theorem low49_0Table : hardAll false 49 0 low49_0Hard = true := by decide +kernel

theorem low49_0Codes : codes false 49 0 low49_0Cuts = true := by decide +kernel

def low49_1Hard : List Nat := []

def low49_1Cuts : Marks := [([], [(1274672, 3336453217, 18), (1310806, 3336398959, 15), (1463495, 3336174083, 6)]),
  ([], [(2020038, 3335410274, 4)])]

theorem low49_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 369, byValue 12⟩ .low 14 5 9 3 49 19 14 14 [(0, 14)] low49_1Hard low49_1Cuts 2 4 = true
  := by decide +kernel

theorem low49_1Table : hardAll false 49 0 low49_1Hard = true := by decide +kernel

theorem low49_1Codes : codes false 49 0 low49_1Cuts = true := by decide +kernel

def low49_2Hard : List Nat := []

def low49_2Cuts : Marks := [([(24, .cols .cell .cell)], []),
  ([], [(2900390, 3334355847, 14), (2947292, 3334304266, 12)])]

theorem low49_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 369, byValue 12⟩ .low 14 5 9 3 49 19 14 14 [(0, 13), (0, 14)] low49_2Hard low49_2Cuts 4 6
  = true := by decide +kernel

theorem low49_2Table : hardAll false 49 0 low49_2Hard = true := by decide +kernel

theorem low49_2Codes : codes false 49 0 low49_2Cuts = true := by decide +kernel

def low49_3Hard : List Nat := []

def low49_3Cuts : Marks := [([], []),
  ([], [(3703218, 3333528124, 29), (3814725, 3333421773, 23)])]

theorem low49_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 369, byValue 12⟩ .low 14 5 9 3 49 19 14 14 [(0, 14)] low49_3Hard low49_3Cuts 6 8 = true
  := by decide +kernel

theorem low49_3Table : hardAll false 49 0 low49_3Hard = true := by decide +kernel

theorem low49_3Codes : codes false 49 0 low49_3Cuts = true := by decide +kernel

def low49_4Hard : List Nat := []

def low49_4Cuts : Marks := [([], [(4307649, 3332974023, 25), (4702925, 3332639331, 0)]),
  ([], [(4733366, 3332614392, 31)])]

theorem low49_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 369, byValue 12⟩ .low 14 5 9 3 49 19 14 14 [(0, 14)] low49_4Hard low49_4Cuts 8 10 = true
  := by decide +kernel

theorem low49_4Table : hardAll false 49 0 low49_4Hard = true := by decide +kernel

theorem low49_4Codes : codes false 49 0 low49_4Cuts = true := by decide +kernel

def low49_5Hard : List Nat := []

def low49_5Cuts : Marks := [([], []),
  ([], [])]

theorem low49_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 369, byValue 12⟩ .low 14 5 9 3 49 19 14 14 [(0, 14)] low49_5Hard low49_5Cuts 10 12 = true
  := by decide +kernel

theorem low49_5Table : hardAll false 49 0 low49_5Hard = true := by decide +kernel

theorem low49_5Codes : codes false 49 0 low49_5Cuts = true := by decide +kernel

def low49_6Hard : List Nat := []

def low49_6Cuts : Marks := [([], []),
  ([], [])]

theorem low49_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 369, byValue 12⟩ .low 14 5 9 3 49 19 14 14 [(0, 14)] low49_6Hard low49_6Cuts 12 14 = true
  := by decide +kernel

theorem low49_6Table : hardAll false 49 0 low49_6Hard = true := by decide +kernel

theorem low49_6Codes : codes false 49 0 low49_6Cuts = true := by decide +kernel

def low49_7Hard : List Nat := []

def low49_7Cuts : Marks := [([], [(7626318, 3330676959, 14)]),
  ([], [])]

theorem low49_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 369, byValue 12⟩ .low 14 5 9 3 49 19 14 14 [(0, 14)] low49_7Hard low49_7Cuts 14 16 = true
  := by decide +kernel

theorem low49_7Table : hardAll false 49 0 low49_7Hard = true := by decide +kernel

theorem low49_7Codes : codes false 49 0 low49_7Cuts = true := by decide +kernel

def low50_0Hard : List Nat := []

def low50_0Cuts : Marks := [([], [(180289, 3329924975, 20)]),
  ([], [(885332, 3328676338, 9), (908524, 3328638483, 8), (1021044, 3328457467, 1)])]

theorem low50_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 368, byValue 12⟩ .low 14 5 9 3 50 19 14 14 [(0, 14)] low50_0Hard low50_0Cuts 0 2 = true
  := by decide +kernel

theorem low50_0Table : hardAll false 50 0 low50_0Hard = true := by decide +kernel

theorem low50_0Codes : codes false 50 0 low50_0Cuts = true := by decide +kernel

def low50_1Hard : List Nat := []

def low50_1Cuts : Marks := [([], []),
  ([], [])]

theorem low50_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 368, byValue 12⟩ .low 14 5 9 3 50 19 14 14 [(0, 14)] low50_1Hard low50_1Cuts 2 4 = true
  := by decide +kernel

theorem low50_1Table : hardAll false 50 0 low50_1Hard = true := by decide +kernel

theorem low50_1Codes : codes false 50 0 low50_1Cuts = true := by decide +kernel

def low50_2Hard : List Nat := []

def low50_2Cuts : Marks := [([], []),
  ([], [])]

theorem low50_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 368, byValue 12⟩ .low 14 5 9 3 50 19 14 14 [(0, 14)] low50_2Hard low50_2Cuts 4 6 = true
  := by decide +kernel

theorem low50_2Table : hardAll false 50 0 low50_2Hard = true := by decide +kernel

theorem low50_2Codes : codes false 50 0 low50_2Cuts = true := by decide +kernel

def low50_3Hard : List Nat := []

def low50_3Cuts : Marks := [([], [(3288691, 3325552981, 23), (3513118, 3325325716, 9)]),
  ([], [])]

theorem low50_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 368, byValue 12⟩ .low 14 5 9 3 50 19 14 14 [(0, 14)] low50_3Hard low50_3Cuts 6 8 = true
  := by decide +kernel

theorem low50_3Table : hardAll false 50 0 low50_3Hard = true := by decide +kernel

theorem low50_3Codes : codes false 50 0 low50_3Cuts = true := by decide +kernel

def low50_4Hard : List Nat := []

def low50_4Cuts : Marks := [([], [(4407949, 3324498825, 18)]),
  ([], [])]

theorem low50_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 368, byValue 12⟩ .low 14 5 9 3 50 19 14 14 [(0, 14)] low50_4Hard low50_4Cuts 8 10 = true
  := by decide +kernel

theorem low50_4Table : hardAll false 50 0 low50_4Hard = true := by decide +kernel

theorem low50_4Codes : codes false 50 0 low50_4Cuts = true := by decide +kernel

def low50_5Hard : List Nat := []

def low50_5Cuts : Marks := [([], [(5327871, 3323761219, 26)]),
  ([], [])]

theorem low50_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 368, byValue 12⟩ .low 14 5 9 3 50 19 14 14 [(0, 14)] low50_5Hard low50_5Cuts 10 12 = true
  := by decide +kernel

theorem low50_5Table : hardAll false 50 0 low50_5Hard = true := by decide +kernel

theorem low50_5Codes : codes false 50 0 low50_5Cuts = true := by decide +kernel

def low50_6Hard : List Nat := []

def low50_6Cuts : Marks := [([], [(6386135, 3323026297, 26), (6571916, 3322908007, 14)]),
  ([], [])]

theorem low50_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 368, byValue 12⟩ .low 14 5 9 3 50 19 14 14 [(0, 14)] low50_6Hard low50_6Cuts 12 14 = true
  := by decide +kernel

theorem low50_6Table : hardAll false 50 0 low50_6Hard = true := by decide +kernel

theorem low50_6Codes : codes false 50 0 low50_6Cuts = true := by decide +kernel

def low50_7Hard : List Nat := []

def low50_7Cuts : Marks := [([], []),
  ([], [(7960197, 3322109177, 26)])]

theorem low50_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 368, byValue 12⟩ .low 14 5 9 3 50 19 14 14 [(0, 14)] low50_7Hard low50_7Cuts 14 16 = true
  := by decide +kernel

theorem low50_7Table : hardAll false 50 0 low50_7Hard = true := by decide +kernel

theorem low50_7Codes : codes false 50 0 low50_7Cuts = true := by decide +kernel

def low51_0Hard : List Nat := []

def low51_0Cuts : Marks := [([], [(89931, 3321711995, 26), (173765, 3321549473, 21)]),
  ([], [(727390, 3320551250, 19), (806545, 3320418350, 14)])]

theorem low51_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 367, byValue 12⟩ .low 14 5 9 3 51 19 14 14 [(0, 14)] low51_0Hard low51_0Cuts 0 2 = true
  := by decide +kernel

theorem low51_0Table : hardAll false 51 0 low51_0Hard = true := by decide +kernel

theorem low51_0Codes : codes false 51 0 low51_0Cuts = true := by decide +kernel

def low51_1Hard : List Nat := []

def low51_1Cuts : Marks := [([], [(1274006, 3319677890, 18), (1346581, 3319569308, 13), (1358492, 3319551642, 13)]),
  ([], [])]

theorem low51_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 367, byValue 12⟩ .low 14 5 9 3 51 19 14 14 [(0, 14)] low51_1Hard low51_1Cuts 2 4 = true
  := by decide +kernel

theorem low51_1Table : hardAll false 51 0 low51_1Hard = true := by decide +kernel

theorem low51_1Codes : codes false 51 0 low51_1Cuts = true := by decide +kernel

def low51_2Hard : List Nat := []

def low51_2Cuts : Marks := [([], [(2263020, 3318325502, 21)]),
  ([], [(2769151, 3317726153, 22)])]

theorem low51_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 367, byValue 12⟩ .low 14 5 9 3 51 19 14 14 [(0, 14)] low51_2Hard low51_2Cuts 4 6 = true
  := by decide +kernel

theorem low51_2Table : hardAll false 51 0 low51_2Hard = true := by decide +kernel

theorem low51_2Codes : codes false 51 0 low51_2Cuts = true := by decide +kernel

def low51_3Hard : List Nat := []

def low51_3Cuts : Marks := [([], [(3510280, 3316940519, 9)]),
  ([], [])]

theorem low51_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 367, byValue 12⟩ .low 14 5 9 3 51 19 14 14 [(0, 14)] low51_3Hard low51_3Cuts 6 8 = true
  := by decide +kernel

theorem low51_3Table : hardAll false 51 0 low51_3Hard = true := by decide +kernel

theorem low51_3Codes : codes false 51 0 low51_3Cuts = true := by decide +kernel

def low51_4Hard : List Nat := []

def low51_4Cuts : Marks := [([], [(4512514, 3316021667, 12)]),
  ([], [])]

theorem low51_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 367, byValue 12⟩ .low 14 5 9 3 51 19 14 14 [(0, 14)] low51_4Hard low51_4Cuts 8 10 = true
  := by decide +kernel

theorem low51_4Table : hardAll false 51 0 low51_4Hard = true := by decide +kernel

theorem low51_4Codes : codes false 51 0 low51_4Cuts = true := by decide +kernel

def low51_5Hard : List Nat := []

def low51_5Cuts : Marks := [([], []),
  ([], [])]

theorem low51_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 367, byValue 12⟩ .low 14 5 9 3 51 19 14 14 [(0, 14)] low51_5Hard low51_5Cuts 10 12 = true
  := by decide +kernel

theorem low51_5Table : hardAll false 51 0 low51_5Hard = true := by decide +kernel

theorem low51_5Codes : codes false 51 0 low51_5Cuts = true := by decide +kernel

def low51_6Hard : List Nat := []

def low51_6Cuts : Marks := [([], []),
  ([], [])]

theorem low51_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 367, byValue 12⟩ .low 14 5 9 3 51 19 14 14 [(0, 14)] low51_6Hard low51_6Cuts 12 14 = true
  := by decide +kernel

theorem low51_6Table : hardAll false 51 0 low51_6Hard = true := by decide +kernel

theorem low51_6Codes : codes false 51 0 low51_6Cuts = true := by decide +kernel

def low51_7Hard : List Nat := []

def low51_7Cuts : Marks := [([], []),
  ([], [])]

theorem low51_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 367, byValue 12⟩ .low 14 5 9 3 51 19 14 14 [(0, 14)] low51_7Hard low51_7Cuts 14 16 = true
  := by decide +kernel

theorem low51_7Table : hardAll false 51 0 low51_7Hard = true := by decide +kernel

theorem low51_7Codes : codes false 51 0 low51_7Cuts = true := by decide +kernel

def low52_0Hard : List Nat := []

def low52_0Cuts : Marks := [([], [(17259, 3313468076, 30), (88885, 3313326616, 26), (210801, 3313091255, 19)]),
  ([], [])]

theorem low52_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 366, byValue 12⟩ .low 14 5 9 3 52 19 14 14 [(0, 14)] low52_0Hard low52_0Cuts 0 2 = true
  := by decide +kernel

theorem low52_0Table : hardAll false 52 0 low52_0Hard = true := by decide +kernel

theorem low52_0Codes : codes false 52 0 low52_0Cuts = true := by decide +kernel

def low52_1Hard : List Nat := []

def low52_1Cuts : Marks := [([], [(1240248, 3311341528, 20), (1351332, 3311174830, 13), (1499110, 3310958872, 4)]),
  ([], [(1700965, 3310674111, 24), (1750572, 3310605866, 21)])]

theorem low52_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 366, byValue 12⟩ .low 14 5 9 3 52 19 14 14 [(0, 14)] low52_1Hard low52_1Cuts 2 4 = true
  := by decide +kernel

theorem low52_1Table : hardAll false 52 0 low52_1Hard = true := by decide +kernel

theorem low52_1Codes : codes false 52 0 low52_1Cuts = true := by decide +kernel

def low52_2Hard : List Nat := []

def low52_2Cuts : Marks := [([], [(2140680, 3310091593, 29), (2299636, 3309892810, 19)]),
  ([], [])]

theorem low52_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 366, byValue 12⟩ .low 14 5 9 3 52 19 14 14 [(0, 14)] low52_2Hard low52_2Cuts 4 6 = true
  := by decide +kernel

theorem low52_2Table : hardAll false 52 0 low52_2Hard = true := by decide +kernel

theorem low52_2Codes : codes false 52 0 low52_2Cuts = true := by decide +kernel

def low52_3Hard : List Nat := []

def low52_3Cuts : Marks := [([], [(3506873, 3308556478, 9), (3520737, 3308542705, 9)]),
  ([], [])]

theorem low52_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 366, byValue 12⟩ .low 14 5 9 3 52 19 14 14 [(0, 14)] low52_3Hard low52_3Cuts 6 8 = true
  := by decide +kernel

theorem low52_3Table : hardAll false 52 0 low52_3Hard = true := by decide +kernel

theorem low52_3Codes : codes false 52 0 low52_3Cuts = true := by decide +kernel

def low52_4Hard : List Nat := []

def low52_4Cuts : Marks := [([], []),
  ([], [])]

theorem low52_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 366, byValue 12⟩ .low 14 5 9 3 52 19 14 14 [(0, 14)] low52_4Hard low52_4Cuts 8 10 = true
  := by decide +kernel

theorem low52_4Table : hardAll false 52 0 low52_4Hard = true := by decide +kernel

theorem low52_4Codes : codes false 52 0 low52_4Cuts = true := by decide +kernel

def low52_5Hard : List Nat := []

def low52_5Cuts : Marks := [([], [(5254831, 3307040703, 31), (5342140, 3306975111, 25)]),
  ([], [])]

theorem low52_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 366, byValue 12⟩ .low 14 5 9 3 52 19 14 14 [(0, 14)] low52_5Hard low52_5Cuts 10 12 = true
  := by decide +kernel

theorem low52_5Table : hardAll false 52 0 low52_5Hard = true := by decide +kernel

theorem low52_5Codes : codes false 52 0 low52_5Cuts = true := by decide +kernel

def low52_6Hard : List Nat := []

def low52_6Cuts : Marks := [([], []),
  ([], [(6938698, 3305907447, 24), (7242820, 3305728801, 5)])]

theorem low52_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 366, byValue 12⟩ .low 14 5 9 3 52 19 14 14 [(0, 14)] low52_6Hard low52_6Cuts 12 14 = true
  := by decide +kernel

theorem low52_6Table : hardAll false 52 0 low52_6Hard = true := by decide +kernel

theorem low52_6Codes : codes false 52 0 low52_6Cuts = true := by decide +kernel

def low52_7Hard : List Nat := []

def low52_7Cuts : Marks := [([], []),
  ([], [])]

theorem low52_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 366, byValue 12⟩ .low 14 5 9 3 52 19 14 14 [(0, 14)] low52_7Hard low52_7Cuts 14 16 = true
  := by decide +kernel

theorem low52_7Table : hardAll false 52 0 low52_7Hard = true := by decide +kernel

theorem low52_7Codes : codes false 52 0 low52_7Cuts = true := by decide +kernel

def low53_0Hard : List Nat := []

def low53_0Cuts : Marks := [([], [(98093, 3304922355, 26), (429110, 3304299818, 5)]),
  ([], [(909104, 3303475845, 8)])]

theorem low53_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 365, byValue 12⟩ .low 14 5 9 3 53 19 14 14 [(0, 14)] low53_0Hard low53_0Cuts 0 2 = true
  := by decide +kernel

theorem low53_0Table : hardAll false 53 0 low53_0Hard = true := by decide +kernel

theorem low53_0Codes : codes false 53 0 low53_0Cuts = true := by decide +kernel

def low53_1Hard : List Nat := []

def low53_1Cuts : Marks := [([], []),
  ([], [(1885399, 3302037460, 12)])]

theorem low53_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 365, byValue 12⟩ .low 14 5 9 3 53 19 14 14 [(0, 14)] low53_1Hard low53_1Cuts 2 4 = true
  := by decide +kernel

theorem low53_1Table : hardAll false 53 0 low53_1Hard = true := by decide +kernel

theorem low53_1Codes : codes false 53 0 low53_1Cuts = true := by decide +kernel

def low53_2Hard : List Nat := []

def low53_2Cuts : Marks := [([], [(2241101, 3301579070, 23), (2487523, 3301279089, 8)]),
  ([], [])]

theorem low53_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 365, byValue 12⟩ .low 14 5 9 3 53 19 14 14 [(0, 14)] low53_2Hard low53_2Cuts 4 6 = true
  := by decide +kernel

theorem low53_2Table : hardAll false 53 0 low53_2Hard = true := by decide +kernel

theorem low53_2Codes : codes false 53 0 low53_2Cuts = true := by decide +kernel

def low53_3Hard : List Nat := []

def low53_3Cuts : Marks := [([], []),
  ([], [(4124885, 3299585914, 4)])]

theorem low53_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 365, byValue 12⟩ .low 14 5 9 3 53 19 14 14 [(0, 14)] low53_3Hard low53_3Cuts 6 8 = true
  := by decide +kernel

theorem low53_3Table : hardAll false 53 0 low53_3Hard = true := by decide +kernel

theorem low53_3Codes : codes false 53 0 low53_3Cuts = true := by decide +kernel

def low53_4Hard : List Nat := []

def low53_4Cuts : Marks := [([], []),
  ([], [])]

theorem low53_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 365, byValue 12⟩ .low 14 5 9 3 53 19 14 14 [(0, 14)] low53_4Hard low53_4Cuts 8 10 = true
  := by decide +kernel

theorem low53_4Table : hardAll false 53 0 low53_4Hard = true := by decide +kernel

theorem low53_4Codes : codes false 53 0 low53_4Cuts = true := by decide +kernel

def low53_5Hard : List Nat := []

def low53_5Cuts : Marks := [([], []),
  ([], [])]

theorem low53_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 365, byValue 12⟩ .low 14 5 9 3 53 19 14 14 [(0, 14)] low53_5Hard low53_5Cuts 10 12 = true
  := by decide +kernel

theorem low53_5Table : hardAll false 53 0 low53_5Hard = true := by decide +kernel

theorem low53_5Codes : codes false 53 0 low53_5Cuts = true := by decide +kernel

def low53_6Hard : List Nat := [7300448]

def low53_6Cuts : Marks := [([], []),
  ([], [(7258482, 3297333536, 4)])]

theorem low53_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 365, byValue 12⟩ .low 14 5 9 3 53 19 14 14 [(0, 14)] low53_6Hard low53_6Cuts 12 14 = true
  := by decide +kernel

theorem low53_6Table : hardAll false 53 0 low53_6Hard = true := by decide +kernel

theorem low53_6Codes : codes false 53 0 low53_6Cuts = true := by decide +kernel

def low53_7Hard : List Nat := [7895478]

def low53_7Cuts : Marks := [([], []),
  ([], [(8145625, 3296850936, 14), (8164841, 3296841056, 13)])]

theorem low53_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 365, byValue 12⟩ .low 14 5 9 3 53 19 14 14 [(0, 14)] low53_7Hard low53_7Cuts 14 16 = true
  := by decide +kernel

theorem low53_7Table : hardAll false 53 0 low53_7Hard = true := by decide +kernel

theorem low53_7Codes : codes false 53 0 low53_7Cuts = true := by decide +kernel

def low54_0Hard : List Nat := []

def low54_0Cuts : Marks := [([(31, .cols .cell .cell)], [(457800, 3295864155, 4)]),
  ([], [])]

theorem low54_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 364, byValue 12⟩ .low 14 5 9 3 54 19 14 14 [(0, 13), (0, 14)] low54_0Hard low54_0Cuts 0 2
  = true := by decide +kernel

theorem low54_0Table : hardAll false 54 0 low54_0Hard = true := by decide +kernel

theorem low54_0Codes : codes false 54 0 low54_0Cuts = true := by decide +kernel

def low54_1Hard : List Nat := []

def low54_1Cuts : Marks := [([], []),
  ([], [])]

theorem low54_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 364, byValue 12⟩ .low 14 5 9 3 54 19 14 14 [(0, 14)] low54_1Hard low54_1Cuts 2 4 = true
  := by decide +kernel

theorem low54_1Table : hardAll false 54 0 low54_1Hard = true := by decide +kernel

theorem low54_1Codes : codes false 54 0 low54_1Cuts = true := by decide +kernel

def low54_2Hard : List Nat := []

def low54_2Cuts : Marks := [([], []),
  ([], [(2884582, 3292439415, 15), (3125548, 3292178145, 1)])]

theorem low54_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 364, byValue 12⟩ .low 14 5 9 3 54 19 14 14 [(0, 14)] low54_2Hard low54_2Cuts 4 6 = true
  := by decide +kernel

theorem low54_2Table : hardAll false 54 0 low54_2Hard = true := by decide +kernel

theorem low54_2Codes : codes false 54 0 low54_2Cuts = true := by decide +kernel

def low54_3Hard : List Nat := []

def low54_3Cuts : Marks := [([], [(3575608, 3291718349, 5), (3665082, 3291631031, 0)]),
  ([], [])]

theorem low54_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 364, byValue 12⟩ .low 14 5 9 3 54 19 14 14 [(0, 14)] low54_3Hard low54_3Cuts 6 8 = true
  := by decide +kernel

theorem low54_3Table : hardAll false 54 0 low54_3Hard = true := by decide +kernel

theorem low54_3Codes : codes false 54 0 low54_3Cuts = true := by decide +kernel

def low54_4Hard : List Nat := []

def low54_4Cuts : Marks := [([], [(4562003, 3290822392, 9)]),
  ([], [(5012422, 3290457133, 14)])]

theorem low54_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 364, byValue 12⟩ .low 14 5 9 3 54 19 14 14 [(0, 14)] low54_4Hard low54_4Cuts 8 10 = true
  := by decide +kernel

theorem low54_4Table : hardAll false 54 0 low54_4Hard = true := by decide +kernel

theorem low54_4Codes : codes false 54 0 low54_4Cuts = true := by decide +kernel

def low54_5Hard : List Nat := []

def low54_5Cuts : Marks := [([], [(5255119, 3290270322, 31)]),
  ([], [])]

theorem low54_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 364, byValue 12⟩ .low 14 5 9 3 54 19 14 14 [(0, 14)] low54_5Hard low54_5Cuts 10 12 = true
  := by decide +kernel

theorem low54_5Table : hardAll false 54 0 low54_5Hard = true := by decide +kernel

theorem low54_5Codes : codes false 54 0 low54_5Cuts = true := by decide +kernel

def low54_6Hard : List Nat := []

def low54_6Cuts : Marks := [([], []),
  ([], [])]

theorem low54_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 364, byValue 12⟩ .low 14 5 9 3 54 19 14 14 [(0, 14)] low54_6Hard low54_6Cuts 12 14 = true
  := by decide +kernel

theorem low54_6Table : hardAll false 54 0 low54_6Hard = true := by decide +kernel

theorem low54_6Codes : codes false 54 0 low54_6Cuts = true := by decide +kernel

def low54_7Hard : List Nat := []

def low54_7Cuts : Marks := [([], []),
  ([], [])]

theorem low54_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 364, byValue 12⟩ .low 14 5 9 3 54 19 14 14 [(0, 14)] low54_7Hard low54_7Cuts 14 16 = true
  := by decide +kernel

theorem low54_7Table : hardAll false 54 0 low54_7Hard = true := by decide +kernel

theorem low54_7Codes : codes false 54 0 low54_7Cuts = true := by decide +kernel

def low55_0Hard : List Nat := []

def low55_0Cuts : Marks := [([], [(85230, 3288184399, 26), (461501, 3287478268, 3)]),
  ([], [(621036, 3287196681, 26), (714976, 3287035489, 20)])]

theorem low55_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 363, byValue 12⟩ .low 14 5 9 3 55 19 14 14 [(0, 14)] low55_0Hard low55_0Cuts 0 2 = true
  := by decide +kernel

theorem low55_0Table : hardAll false 55 0 low55_0Hard = true := by decide +kernel

theorem low55_0Codes : codes false 55 0 low55_0Cuts = true := by decide +kernel

def low55_1Hard : List Nat := []

def low55_1Cuts : Marks := [([], []),
  ([], [(1861439, 3285306330, 14)])]

theorem low55_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 363, byValue 12⟩ .low 14 5 9 3 55 19 14 14 [(0, 14)] low55_1Hard low55_1Cuts 2 4 = true
  := by decide +kernel

theorem low55_1Table : hardAll false 55 0 low55_1Hard = true := by decide +kernel

theorem low55_1Codes : codes false 55 0 low55_1Cuts = true := by decide +kernel

def low55_2Hard : List Nat := []

def low55_2Cuts : Marks := [([], []),
  ([], [])]

theorem low55_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 363, byValue 12⟩ .low 14 5 9 3 55 19 14 14 [(0, 14)] low55_2Hard low55_2Cuts 4 6 = true
  := by decide +kernel

theorem low55_2Table : hardAll false 55 0 low55_2Hard = true := by decide +kernel

theorem low55_2Codes : codes false 55 0 low55_2Cuts = true := by decide +kernel

def low55_3Hard : List Nat := []

def low55_3Cuts : Marks := [([], []),
  ([], [(4085590, 3282858166, 6)])]

theorem low55_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 363, byValue 12⟩ .low 14 5 9 3 55 19 14 14 [(0, 14)] low55_3Hard low55_3Cuts 6 8 = true
  := by decide +kernel

theorem low55_3Table : hardAll false 55 0 low55_3Hard = true := by decide +kernel

theorem low55_3Codes : codes false 55 0 low55_3Cuts = true := by decide +kernel

def low55_4Hard : List Nat := []

def low55_4Cuts : Marks := [([], [(4205176, 3282751032, 31)]),
  ([(11, .cols .cell .cell)], [(4911068, 3282157891, 20)])]

theorem low55_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 363, byValue 12⟩ .low 14 5 9 3 55 19 14 14 [(0, 13), (0, 14)] low55_4Hard low55_4Cuts 8
  10 = true := by decide +kernel

theorem low55_4Table : hardAll false 55 0 low55_4Hard = true := by decide +kernel

theorem low55_4Codes : codes false 55 0 low55_4Cuts = true := by decide +kernel

def low55_5Hard : List Nat := []

def low55_5Cuts : Marks := [([], []),
  ([], [])]

theorem low55_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 363, byValue 12⟩ .low 14 5 9 3 55 19 14 14 [(0, 14)] low55_5Hard low55_5Cuts 10 12 = true
  := by decide +kernel

theorem low55_5Table : hardAll false 55 0 low55_5Hard = true := by decide +kernel

theorem low55_5Codes : codes false 55 0 low55_5Cuts = true := by decide +kernel

def low55_6Hard : List Nat := []

def low55_6Cuts : Marks := [([], [(6722532, 3280889337, 5)]),
  ([], [])]

theorem low55_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 363, byValue 12⟩ .low 14 5 9 3 55 19 14 14 [(0, 14)] low55_6Hard low55_6Cuts 12 14 = true
  := by decide +kernel

theorem low55_6Table : hardAll false 55 0 low55_6Hard = true := by decide +kernel

theorem low55_6Codes : codes false 55 0 low55_6Cuts = true := by decide +kernel

def low55_7Hard : List Nat := []

def low55_7Cuts : Marks := [([], []),
  ([], [])]

theorem low55_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 363, byValue 12⟩ .low 14 5 9 3 55 19 14 14 [(0, 14)] low55_7Hard low55_7Cuts 14 16 = true
  := by decide +kernel

theorem low55_7Table : hardAll false 55 0 low55_7Hard = true := by decide +kernel

theorem low55_7Codes : codes false 55 0 low55_7Cuts = true := by decide +kernel

def low56_0Hard : List Nat := []

def low56_0Cuts : Marks := [([], [(90421, 3279804219, 26), (289295, 3279423820, 14), (439941, 3279147078, 5)]),
  ([], [(735466, 3278630736, 19), (920127, 3278324737, 7)])]

theorem low56_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 362, byValue 12⟩ .low 14 5 9 3 56 19 14 14 [(0, 14)] low56_0Hard low56_0Cuts 0 2 = true
  := by decide +kernel

theorem low56_0Table : hardAll false 56 0 low56_0Hard = true := by decide +kernel

theorem low56_0Codes : codes false 56 0 low56_0Cuts = true := by decide +kernel

def low56_1Hard : List Nat := []

def low56_1Cuts : Marks := [([], [(1496288, 3277443475, 4)]),
  ([], [])]

theorem low56_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 362, byValue 12⟩ .low 14 5 9 3 56 19 14 14 [(0, 14)] low56_1Hard low56_1Cuts 2 4 = true
  := by decide +kernel

theorem low56_1Table : hardAll false 56 0 low56_1Hard = true := by decide +kernel

theorem low56_1Codes : codes false 56 0 low56_1Cuts = true := by decide +kernel

def low56_2Hard : List Nat := []

def low56_2Cuts : Marks := [([], [(2213751, 3276479977, 24)]),
  ([], [(2882575, 3275692264, 16), (3091568, 3275464941, 3)])]

theorem low56_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 362, byValue 12⟩ .low 14 5 9 3 56 19 14 14 [(0, 14)] low56_2Hard low56_2Cuts 4 6 = true
  := by decide +kernel

theorem low56_2Table : hardAll false 56 0 low56_2Hard = true := by decide +kernel

theorem low56_2Codes : codes false 56 0 low56_2Cuts = true := by decide +kernel

def low56_3Hard : List Nat := []

def low56_3Cuts : Marks := [([], [(3601102, 3274943930, 4)]),
  ([], [(3681061, 3274866164, 31), (3950984, 3274611084, 14)])]

theorem low56_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 362, byValue 12⟩ .low 14 5 9 3 56 19 14 14 [(0, 14)] low56_3Hard low56_3Cuts 6 8 = true
  := by decide +kernel

theorem low56_3Table : hardAll false 56 0 low56_3Hard = true := by decide +kernel

theorem low56_3Codes : codes false 56 0 low56_3Cuts = true := by decide +kernel

def low56_4Hard : List Nat := []

def low56_4Cuts : Marks := [([], [(4632528, 3274014077, 5)]),
  ([], [])]

theorem low56_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 362, byValue 12⟩ .low 14 5 9 3 56 19 14 14 [(0, 14)] low56_4Hard low56_4Cuts 8 10 = true
  := by decide +kernel

theorem low56_4Table : hardAll false 56 0 low56_4Hard = true := by decide +kernel

theorem low56_4Codes : codes false 56 0 low56_4Cuts = true := by decide +kernel

def low56_5Hard : List Nat := []

def low56_5Cuts : Marks := [([], [(5462851, 3273366129, 18)]),
  ([], [])]

theorem low56_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 362, byValue 12⟩ .low 14 5 9 3 56 19 14 14 [(0, 14)] low56_5Hard low56_5Cuts 10 12 = true
  := by decide +kernel

theorem low56_5Table : hardAll false 56 0 low56_5Hard = true := by decide +kernel

theorem low56_5Codes : codes false 56 0 low56_5Cuts = true := by decide +kernel

end AsIf.Digamma
