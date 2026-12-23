import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades far86, far87, far88, far89, far90, far91, far92, far93, far94. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def far86_4Hard : List Nat := []

def far86_4Cuts : Marks := [([], []),
  ([], [(4759439, 1098591646, 29), (5137957, 1098621406, 6), (5138086, 1098621417, 6)])]

theorem far86_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 22 86 19 14 14 [(0, 14)] far86_4Hard far86_4Cuts 8 10 = true
  := by decide +kernel

theorem far86_4Table : hardAll false 86 0 far86_4Hard = true := by decide +kernel

theorem far86_4Codes : codes false 86 0 far86_4Cuts = true := by decide +kernel

def far86_5Hard : List Nat := []

def far86_5Cuts : Marks := [([], []),
  ([], [(6247826, 1098704095, 2), (6274357, 1098705995, 1)])]

theorem far86_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 22 86 19 14 14 [(0, 14)] far86_5Hard far86_5Cuts 10 12 =
  true := by decide +kernel

theorem far86_5Table : hardAll false 86 0 far86_5Hard = true := by decide +kernel

theorem far86_5Codes : codes false 86 0 far86_5Cuts = true := by decide +kernel

def far86_6Hard : List Nat := []

def far86_6Cuts : Marks := [([], [(6572159, 1098727077, 14)]),
  ([], [(7313065, 1098777762, 1)])]

theorem far86_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 22 86 19 14 14 [(0, 14)] far86_6Hard far86_6Cuts 12 14 =
  true := by decide +kernel

theorem far86_6Table : hardAll false 86 0 far86_6Hard = true := by decide +kernel

theorem far86_6Codes : codes false 86 0 far86_6Cuts = true := by decide +kernel

def far86_7Hard : List Nat := []

def far86_7Cuts : Marks := [([], [(7513643, 1098791071, 21), (7635294, 1098799063, 13), (7664141, 1098800949, 12), (7678538, 1098801888, 11)]),
  ([], [(8032335, 1098824727, 21)])]

theorem far86_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 22 86 19 14 14 [(0, 14)] far86_7Hard far86_7Cuts 14 16 =
  true := by decide +kernel

theorem far86_7Table : hardAll false 86 0 far86_7Hard = true := by decide +kernel

theorem far86_7Codes : codes false 86 0 far86_7Cuts = true := by decide +kernel

def far87_0Hard : List Nat := []

def far87_0Cuts : Marks := [([(2, .cols (.cols .cell .cell) .cell)], [(145130, 1098865221, 23)]),
  ([], [(568402, 1098911815, 29)])]

theorem far87_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 23 87 19 14 14 [(0, 12), (0, 13), (0, 14)] far87_0Hard
  far87_0Cuts 0 2 = true := by decide +kernel

theorem far87_0Table : hardAll false 87 0 far87_0Hard = true := by decide +kernel

theorem far87_0Codes : codes false 87 0 far87_0Cuts = true := by decide +kernel

def far87_1Hard : List Nat := []

def far87_1Cuts : Marks := [([], [(1253008, 1098950429, 19), (1387000, 1098957666, 11)]),
  ([], [(1592249, 1098968560, 30), (1602782, 1098969113, 30)])]

theorem far87_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 23 87 19 14 14 [(0, 14)] far87_1Hard far87_1Cuts 2 4 = true
  := by decide +kernel

theorem far87_1Table : hardAll false 87 0 far87_1Hard = true := by decide +kernel

theorem far87_1Codes : codes false 87 0 far87_1Cuts = true := by decide +kernel

def far87_2Hard : List Nat := []

def far87_2Cuts : Marks := [([], []),
  ([], [])]

theorem far87_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 23 87 19 14 14 [(0, 14)] far87_2Hard far87_2Cuts 4 6 = true
  := by decide +kernel

theorem far87_2Table : hardAll false 87 0 far87_2Hard = true := by decide +kernel

theorem far87_2Codes : codes false 87 0 far87_2Cuts = true := by decide +kernel

def far87_3Hard : List Nat := []

def far87_3Cuts : Marks := [([], []),
  ([], [(3698300, 1099068936, 30), (4049151, 1099083938, 8)])]

theorem far87_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 23 87 19 14 14 [(0, 14)] far87_3Hard far87_3Cuts 6 8 = true
  := by decide +kernel

theorem far87_3Table : hardAll false 87 0 far87_3Hard = true := by decide +kernel

theorem far87_3Codes : codes false 87 0 far87_3Cuts = true := by decide +kernel

def far87_4Hard : List Nat := []

def far87_4Cuts : Marks := [([], []),
  ([], [])]

theorem far87_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 23 87 19 14 14 [(0, 14)] far87_4Hard far87_4Cuts 8 10 = true
  := by decide +kernel

theorem far87_4Table : hardAll false 87 0 far87_4Hard = true := by decide +kernel

theorem far87_4Codes : codes false 87 0 far87_4Cuts = true := by decide +kernel

def far87_5Hard : List Nat := []

def far87_5Cuts : Marks := [([], [(5440821, 1099139545, 19)]),
  ([], [(6270176, 1099170080, 1)])]

theorem far87_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 23 87 19 14 14 [(0, 14)] far87_5Hard far87_5Cuts 10 12 =
  true := by decide +kernel

theorem far87_5Table : hardAll false 87 0 far87_5Hard = true := by decide +kernel

theorem far87_5Codes : codes false 87 0 far87_5Cuts = true := by decide +kernel

def far87_6Hard : List Nat := []

def far87_6Cuts : Marks := [([], [(6647768, 1099183415, 10), (6747241, 1099186872, 4)]),
  ([], [(7142127, 1099200375, 12), (7299384, 1099205657, 2)])]

theorem far87_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 23 87 19 14 14 [(0, 14)] far87_6Hard far87_6Cuts 12 14 =
  true := by decide +kernel

theorem far87_6Table : hardAll false 87 0 far87_6Hard = true := by decide +kernel

theorem far87_6Codes : codes false 87 0 far87_6Cuts = true := by decide +kernel

def far87_7Hard : List Nat := []

def far87_7Cuts : Marks := [([], [(7685235, 1099218395, 10), (7838239, 1099223363, 1)]),
  ([], [(8240039, 1099236186, 9)])]

theorem far87_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 23 87 19 14 14 [(0, 14)] far87_7Hard far87_7Cuts 14 16 =
  true := by decide +kernel

theorem far87_7Table : hardAll false 87 0 far87_7Hard = true := by decide +kernel

theorem far87_7Codes : codes false 87 0 far87_7Cuts = true := by decide +kernel

def far88_0Hard : List Nat := []

def far88_0Cuts : Marks := [([], [(256129, 1099256619, 16)]),
  ([], [(623380, 1099278432, 25)])]

theorem far88_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 24 88 19 14 14 [(0, 14)] far88_0Hard far88_0Cuts 0 2 = true
  := by decide +kernel

theorem far88_0Table : hardAll false 88 0 far88_0Hard = true := by decide +kernel

theorem far88_0Codes : codes false 88 0 far88_0Cuts = true := by decide +kernel

def far88_1Hard : List Nat := []

def far88_1Cuts : Marks := [([], []),
  ([], [])]

theorem far88_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 24 88 19 14 14 [(0, 14)] far88_1Hard far88_1Cuts 2 4 = true
  := by decide +kernel

theorem far88_1Table : hardAll false 88 0 far88_1Hard = true := by decide +kernel

theorem far88_1Codes : codes false 88 0 far88_1Cuts = true := by decide +kernel

def far88_2Hard : List Nat := []

def far88_2Cuts : Marks := [([], [(2557053, 1099380347, 3)]),
  ([], [(2827035, 1099393121, 19)])]

theorem far88_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 24 88 19 14 14 [(0, 14)] far88_2Hard far88_2Cuts 4 6 = true
  := by decide +kernel

theorem far88_2Table : hardAll false 88 0 far88_2Hard = true := by decide +kernel

theorem far88_2Codes : codes false 88 0 far88_2Cuts = true := by decide +kernel

def far88_3Hard : List Nat := []

def far88_3Cuts : Marks := [([], []),
  ([], [(3849906, 1099438881, 21)])]

theorem far88_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 24 88 19 14 14 [(0, 14)] far88_3Hard far88_3Cuts 6 8 = true
  := by decide +kernel

theorem far88_3Table : hardAll false 88 0 far88_3Hard = true := by decide +kernel

theorem far88_3Codes : codes false 88 0 far88_3Cuts = true := by decide +kernel

def far88_4Hard : List Nat := []

def far88_4Cuts : Marks := [([], [(4699470, 1099474067, 1)]),
  ([], [])]

theorem far88_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 24 88 19 14 14 [(0, 14)] far88_4Hard far88_4Cuts 8 10 = true
  := by decide +kernel

theorem far88_4Table : hardAll false 88 0 far88_4Hard = true := by decide +kernel

theorem far88_4Codes : codes false 88 0 far88_4Cuts = true := by decide +kernel

def far88_5Hard : List Nat := []

def far88_5Cuts : Marks := [([], []),
  ([], [])]

theorem far88_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 24 88 19 14 14 [(0, 14)] far88_5Hard far88_5Cuts 10 12 =
  true := by decide +kernel

theorem far88_5Table : hardAll false 88 0 far88_5Hard = true := by decide +kernel

theorem far88_5Codes : codes false 88 0 far88_5Cuts = true := by decide +kernel

def far88_6Hard : List Nat := []

def far88_6Cuts : Marks := [([], [(6693416, 1099548412, 7)]),
  ([], [(6827776, 1099553062, 31), (7168669, 1099564678, 10)])]

theorem far88_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 24 88 19 14 14 [(0, 14)] far88_6Hard far88_6Cuts 12 14 =
  true := by decide +kernel

theorem far88_6Table : hardAll false 88 0 far88_6Hard = true := by decide +kernel

theorem far88_6Codes : codes false 88 0 far88_6Cuts = true := by decide +kernel

def far88_7Hard : List Nat := []

def far88_7Cuts : Marks := [([], []),
  ([], [(8124746, 1099595948, 16)])]

theorem far88_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 24 88 19 14 14 [(0, 14)] far88_7Hard far88_7Cuts 14 16 =
  true := by decide +kernel

theorem far88_7Table : hardAll false 88 0 far88_7Hard = true := by decide +kernel

theorem far88_7Codes : codes false 88 0 far88_7Cuts = true := by decide +kernel

def far89_0Hard : List Nat := []

def far89_0Cuts : Marks := [([], []),
  ([], [(554071, 1099637793, 30), (579556, 1099639285, 28), (660520, 1099643997, 23), (828567, 1099653643, 13), (990392, 1099662768, 3)])]

theorem far89_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 25 89 19 14 14 [(0, 14)] far89_0Hard far89_0Cuts 0 2 = true
  := by decide +kernel

theorem far89_0Table : hardAll false 89 0 far89_0Hard = true := by decide +kernel

theorem far89_0Codes : codes false 89 0 far89_0Cuts = true := by decide +kernel

def far89_1Hard : List Nat := []

def far89_1Cuts : Marks := [([], [(1173078, 1099672883, 24)]),
  ([], [(1584399, 1099694964, 31)])]

theorem far89_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 25 89 19 14 14 [(0, 14)] far89_1Hard far89_1Cuts 2 4 = true
  := by decide +kernel

theorem far89_1Table : hardAll false 89 0 far89_1Hard = true := by decide +kernel

theorem far89_1Codes : codes false 89 0 far89_1Cuts = true := by decide +kernel

def far89_2Hard : List Nat := []

def far89_2Cuts : Marks := [([], []),
  ([], [(2654274, 1099748391, 29)])]

theorem far89_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 25 89 19 14 14 [(0, 14)] far89_2Hard far89_2Cuts 4 6 = true
  := by decide +kernel

theorem far89_2Table : hardAll false 89 0 far89_2Hard = true := by decide +kernel

theorem far89_2Codes : codes false 89 0 far89_2Cuts = true := by decide +kernel

def far89_3Hard : List Nat := []

def far89_3Cuts : Marks := [([], [(3483218, 1099786341, 11)]),
  ([], [(3808129, 1099800497, 23)])]

theorem far89_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 25 89 19 14 14 [(0, 14)] far89_3Hard far89_3Cuts 6 8 = true
  := by decide +kernel

theorem far89_3Table : hardAll false 89 0 far89_3Hard = true := by decide +kernel

theorem far89_3Codes : codes false 89 0 far89_3Cuts = true := by decide +kernel

def far89_4Hard : List Nat := []

def far89_4Cuts : Marks := [([], []),
  ([], [(4992357, 1099849080, 15)])]

theorem far89_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 25 89 19 14 14 [(0, 14)] far89_4Hard far89_4Cuts 8 10 = true
  := by decide +kernel

theorem far89_4Table : hardAll false 89 0 far89_4Hard = true := by decide +kernel

theorem far89_4Codes : codes false 89 0 far89_4Cuts = true := by decide +kernel

def far89_5Hard : List Nat := []

def far89_5Cuts : Marks := [([], [(5311010, 1099861419, 27), (5662153, 1099874688, 6)]),
  ([], [(5780703, 1099879093, 31)])]

theorem far89_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 25 89 19 14 14 [(0, 14)] far89_5Hard far89_5Cuts 10 12 =
  true := by decide +kernel

theorem far89_5Table : hardAll false 89 0 far89_5Hard = true := by decide +kernel

theorem far89_5Codes : codes false 89 0 far89_5Cuts = true := by decide +kernel

def far89_6Hard : List Nat := []

def far89_6Cuts : Marks := [([], [(6531707, 1099906170, 17), (6793285, 1099915281, 1)]),
  ([], [])]

theorem far89_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 25 89 19 14 14 [(0, 14)] far89_6Hard far89_6Cuts 12 14 =
  true := by decide +kernel

theorem far89_6Table : hardAll false 89 0 far89_6Hard = true := by decide +kernel

theorem far89_6Codes : codes false 89 0 far89_6Cuts = true := by decide +kernel

def far89_7Hard : List Nat := []

def far89_7Cuts : Marks := [([], [(7791247, 1099948660, 4)]),
  ([], [])]

theorem far89_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 25 89 19 14 14 [(0, 14)] far89_7Hard far89_7Cuts 14 16 =
  true := by decide +kernel

theorem far89_7Table : hardAll false 89 0 far89_7Hard = true := by decide +kernel

theorem far89_7Codes : codes false 89 0 far89_7Cuts = true := by decide +kernel

def far90_0Hard : List Nat := []

def far90_0Cuts : Marks := [([], []),
  ([], [])]

theorem far90_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 26 90 19 14 14 [(0, 14)] far90_0Hard far90_0Cuts 0 2 = true
  := by decide +kernel

theorem far90_0Table : hardAll false 90 0 far90_0Hard = true := by decide +kernel

theorem far90_0Codes : codes false 90 0 far90_0Cuts = true := by decide +kernel

def far90_1Hard : List Nat := []

def far90_1Cuts : Marks := [([], [(1108214, 1100032723, 28), (1568476, 1100057536, 0)]),
  ([], [])]

theorem far90_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 26 90 19 14 14 [(0, 14)] far90_1Hard far90_1Cuts 2 4 = true
  := by decide +kernel

theorem far90_1Table : hardAll false 90 0 far90_1Hard = true := by decide +kernel

theorem far90_1Codes : codes false 90 0 far90_1Cuts = true := by decide +kernel

def far90_2Hard : List Nat := []

def far90_2Cuts : Marks := [([], [(2098883, 1100084746, 31), (2147845, 1100087187, 28), (2330665, 1100096206, 17), (2569764, 1100107773, 3)]),
  ([], [])]

theorem far90_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 26 90 19 14 14 [(0, 14)] far90_2Hard far90_2Cuts 4 6 = true
  := by decide +kernel

theorem far90_2Table : hardAll false 90 0 far90_2Hard = true := by decide +kernel

theorem far90_2Codes : codes false 90 0 far90_2Cuts = true := by decide +kernel

def far90_3Hard : List Nat := []

def far90_3Cuts : Marks := [([], [(3427921, 1100147301, 14), (3479737, 1100149596, 11)]),
  ([], [])]

theorem far90_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 26 90 19 14 14 [(0, 14)] far90_3Hard far90_3Cuts 6 8 = true
  := by decide +kernel

theorem far90_3Table : hardAll false 90 0 far90_3Hard = true := by decide +kernel

theorem far90_3Codes : codes false 90 0 far90_3Cuts = true := by decide +kernel

def far90_4Hard : List Nat := []

def far90_4Cuts : Marks := [([], []),
  ([], [])]

theorem far90_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 26 90 19 14 14 [(0, 14)] far90_4Hard far90_4Cuts 8 10 = true
  := by decide +kernel

theorem far90_4Table : hardAll false 90 0 far90_4Hard = true := by decide +kernel

theorem far90_4Codes : codes false 90 0 far90_4Cuts = true := by decide +kernel

def far90_5Hard : List Nat := []

def far90_5Cuts : Marks := [([], [(5544256, 1100233679, 13)]),
  ([], [])]

theorem far90_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 26 90 19 14 14 [(0, 14)] far90_5Hard far90_5Cuts 10 12 =
  true := by decide +kernel

theorem far90_5Table : hardAll false 90 0 far90_5Hard = true := by decide +kernel

theorem far90_5Codes : codes false 90 0 far90_5Cuts = true := by decide +kernel

def far90_6Hard : List Nat := []

def far90_6Cuts : Marks := [([], []),
  ([], [(6997381, 1100285692, 20), (7025844, 1100286661, 19)])]

theorem far90_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 26 90 19 14 14 [(0, 14)] far90_6Hard far90_6Cuts 12 14 =
  true := by decide +kernel

theorem far90_6Table : hardAll false 90 0 far90_6Hard = true := by decide +kernel

theorem far90_6Codes : codes false 90 0 far90_6Cuts = true := by decide +kernel

def far90_7Hard : List Nat := []

def far90_7Cuts : Marks := [([], []),
  ([], [(8146351, 1100323450, 14)])]

theorem far90_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 26 90 19 14 14 [(0, 14)] far90_7Hard far90_7Cuts 14 16 =
  true := by decide +kernel

theorem far90_7Table : hardAll false 90 0 far90_7Hard = true := by decide +kernel

theorem far90_7Codes : codes false 90 0 far90_7Cuts = true := by decide +kernel

def far91_0Hard : List Nat := []

def far91_0Cuts : Marks := [([], [(166793, 1100341399, 21), (413270, 1100356289, 6)]),
  ([], [(553329, 1100364566, 30)])]

theorem far91_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 27 91 19 14 14 [(0, 14)] far91_0Hard far91_0Cuts 0 2 = true
  := by decide +kernel

theorem far91_0Table : hardAll false 91 0 far91_0Hard = true := by decide +kernel

theorem far91_0Codes : codes false 91 0 far91_0Cuts = true := by decide +kernel

def far91_1Hard : List Nat := []

def far91_1Cuts : Marks := [([], []),
  ([], [(1657108, 1100425591, 26), (1985922, 1100442477, 6)])]

theorem far91_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 27 91 19 14 14 [(0, 14)] far91_1Hard far91_1Cuts 2 4 = true
  := by decide +kernel

theorem far91_1Table : hardAll false 91 0 far91_1Hard = true := by decide +kernel

theorem far91_1Codes : codes false 91 0 far91_1Cuts = true := by decide +kernel

def far91_2Hard : List Nat := []

def far91_2Cuts : Marks := [([], []),
  ([], [(2820293, 1100483032, 19)])]

theorem far91_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 27 91 19 14 14 [(0, 14)] far91_2Hard far91_2Cuts 4 6 = true
  := by decide +kernel

theorem far91_2Table : hardAll false 91 0 far91_2Hard = true := by decide +kernel

theorem far91_2Codes : codes false 91 0 far91_2Cuts = true := by decide +kernel

def far91_3Hard : List Nat := []

def far91_3Cuts : Marks := [([], [(3274744, 1100503870, 24)]),
  ([], [(3891779, 1100530898, 18)])]

theorem far91_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 27 91 19 14 14 [(0, 14)] far91_3Hard far91_3Cuts 6 8 = true
  := by decide +kernel

theorem far91_3Table : hardAll false 91 0 far91_3Hard = true := by decide +kernel

theorem far91_3Codes : codes false 91 0 far91_3Cuts = true := by decide +kernel

def far91_4Hard : List Nat := []

def far91_4Cuts : Marks := [([], [(4195859, 1100543721, 31)]),
  ([], [])]

theorem far91_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 27 91 19 14 14 [(0, 14)] far91_4Hard far91_4Cuts 8 10 = true
  := by decide +kernel

theorem far91_4Table : hardAll false 91 0 far91_4Hard = true := by decide +kernel

theorem far91_4Codes : codes false 91 0 far91_4Cuts = true := by decide +kernel

def far91_5Hard : List Nat := [5557184]

def far91_5Cuts : Marks := [([], [(5332257, 1100589048, 26), (5368000, 1100590413, 24)]),
  ([], [(5786366, 1100606120, 30), (6045555, 1100615619, 15)])]

theorem far91_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 27 91 19 14 14 [(0, 14)] far91_5Hard far91_5Cuts 10 12 =
  true := by decide +kernel

theorem far91_5Table : hardAll false 91 0 far91_5Hard = true := by decide +kernel

theorem far91_5Codes : codes false 91 0 far91_5Cuts = true := by decide +kernel

def far91_6Hard : List Nat := []

def far91_6Cuts : Marks := [([], [(6634151, 1100636574, 11)]),
  ([], [(6934598, 1100646956, 24)])]

theorem far91_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 27 91 19 14 14 [(0, 14)] far91_6Hard far91_6Cuts 12 14 =
  true := by decide +kernel

theorem far91_6Table : hardAll false 91 0 far91_6Hard = true := by decide +kernel

theorem far91_6Codes : codes false 91 0 far91_6Cuts = true := by decide +kernel

def far91_7Hard : List Nat := []

def far91_7Cuts : Marks := [([], [(7636745, 1100670447, 13)]),
  ([], [(8041639, 1100683529, 21)])]

theorem far91_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 27 91 19 14 14 [(0, 14)] far91_7Hard far91_7Cuts 14 16 =
  true := by decide +kernel

theorem far91_7Table : hardAll false 91 0 far91_7Hard = true := by decide +kernel

theorem far91_7Codes : codes false 91 0 far91_7Cuts = true := by decide +kernel

def far92_0Hard : List Nat := [812473]

def far92_0Cuts : Marks := [([], [(60836, 1100698273, 28)]),
  ([], [(825012, 1100743668, 13)])]

theorem far92_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 28 92 19 14 14 [(0, 14)] far92_0Hard far92_0Cuts 0 2 = true
  := by decide +kernel

theorem far92_0Table : hardAll false 92 0 far92_0Hard = true := by decide +kernel

theorem far92_0Codes : codes false 92 0 far92_0Cuts = true := by decide +kernel

def far92_1Hard : List Nat := []

def far92_1Cuts : Marks := [([], []),
  ([], [])]

theorem far92_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 28 92 19 14 14 [(0, 14)] far92_1Hard far92_1Cuts 2 4 = true
  := by decide +kernel

theorem far92_1Table : hardAll false 92 0 far92_1Hard = true := by decide +kernel

theorem far92_1Codes : codes false 92 0 far92_1Cuts = true := by decide +kernel

def far92_2Hard : List Nat := []

def far92_2Cuts : Marks := [([], []),
  ([], [(2933449, 1100851708, 12)])]

theorem far92_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 28 92 19 14 14 [(0, 14)] far92_2Hard far92_2Cuts 4 6 = true
  := by decide +kernel

theorem far92_2Table : hardAll false 92 0 far92_2Hard = true := by decide +kernel

theorem far92_2Codes : codes false 92 0 far92_2Cuts = true := by decide +kernel

def far92_3Hard : List Nat := []

def far92_3Cuts : Marks := [([], [(3305445, 1100868657, 22), (3459528, 1100875519, 12), (3515251, 1100877980, 9)]),
  ([], [(3820622, 1100891259, 22)])]

theorem far92_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 28 92 19 14 14 [(0, 14)] far92_3Hard far92_3Cuts 6 8 = true
  := by decide +kernel

theorem far92_3Table : hardAll false 92 0 far92_3Hard = true := by decide +kernel

theorem far92_3Codes : codes false 92 0 far92_3Cuts = true := by decide +kernel

def far92_4Hard : List Nat := []

def far92_4Cuts : Marks := [([], [(4487910, 1100919158, 14)]),
  ([], [(5168764, 1100946173, 4), (5193896, 1100947144, 2)])]

theorem far92_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 28 92 19 14 14 [(0, 14)] far92_4Hard far92_4Cuts 8 10 = true
  := by decide +kernel

theorem far92_4Table : hardAll false 92 0 far92_4Hard = true := by decide +kernel

theorem far92_4Codes : codes false 92 0 far92_4Cuts = true := by decide +kernel

def far92_5Hard : List Nat := []

def far92_5Cuts : Marks := [([], [(5371523, 1100953955, 24)]),
  ([], [])]

theorem far92_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 28 92 19 14 14 [(0, 14)] far92_5Hard far92_5Cuts 10 12 =
  true := by decide +kernel

theorem far92_5Table : hardAll false 92 0 far92_5Hard = true := by decide +kernel

theorem far92_5Codes : codes false 92 0 far92_5Cuts = true := by decide +kernel

def far92_6Hard : List Nat := []

def far92_6Cuts : Marks := [([], [(6366426, 1100990556, 27)]),
  ([], [(7222351, 1101020120, 7)])]

theorem far92_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 28 92 19 14 14 [(0, 14)] far92_6Hard far92_6Cuts 12 14 =
  true := by decide +kernel

theorem far92_6Table : hardAll false 92 0 far92_6Hard = true := by decide +kernel

theorem far92_6Codes : codes false 92 0 far92_6Cuts = true := by decide +kernel

def far92_7Hard : List Nat := []

def far92_7Cuts : Marks := [([], []),
  ([], [])]

theorem far92_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 28 92 19 14 14 [(0, 14)] far92_7Hard far92_7Cuts 14 16 =
  true := by decide +kernel

theorem far92_7Table : hardAll false 92 0 far92_7Hard = true := by decide +kernel

theorem far92_7Codes : codes false 92 0 far92_7Cuts = true := by decide +kernel

def far93_0Hard : List Nat := []

def far93_0Cuts : Marks := [([], []),
  ([], [(786558, 1101104884, 15)])]

theorem far93_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 29 93 19 14 14 [(0, 14)] far93_0Hard far93_0Cuts 0 2 = true
  := by decide +kernel

theorem far93_0Table : hardAll false 93 0 far93_0Hard = true := by decide +kernel

theorem far93_0Codes : codes false 93 0 far93_0Cuts = true := by decide +kernel

def far93_1Hard : List Nat := []

def far93_1Cuts : Marks := [([], [(1228846, 1101129567, 20), (1234002, 1101129848, 20)]),
  ([], [(1733455, 1101156378, 22), (1828246, 1101161264, 16)])]

theorem far93_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 29 93 19 14 14 [(0, 14)] far93_1Hard far93_1Cuts 2 4 = true
  := by decide +kernel

theorem far93_1Table : hardAll false 93 0 far93_1Hard = true := by decide +kernel

theorem far93_1Codes : codes false 93 0 far93_1Cuts = true := by decide +kernel

def far93_2Hard : List Nat := []

def far93_2Cuts : Marks := [([], [(2245396, 1101182245, 22)]),
  ([], [])]

theorem far93_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 29 93 19 14 14 [(0, 14)] far93_2Hard far93_2Cuts 4 6 = true
  := by decide +kernel

theorem far93_2Table : hardAll false 93 0 far93_2Hard = true := by decide +kernel

theorem far93_2Codes : codes false 93 0 far93_2Cuts = true := by decide +kernel

def far93_3Hard : List Nat := []

def far93_3Cuts : Marks := [([], [(3222018, 1101228311, 27), (3316318, 1101232553, 21)]),
  ([], [])]

theorem far93_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 29 93 19 14 14 [(0, 14)] far93_3Hard far93_3Cuts 6 8 = true
  := by decide +kernel

theorem far93_3Table : hardAll false 93 0 far93_3Hard = true := by decide +kernel

theorem far93_3Codes : codes false 93 0 far93_3Cuts = true := by decide +kernel

def far93_4Hard : List Nat := []

def far93_4Cuts : Marks := [([], [(4203098, 1101270841, 31), (4232240, 1101272052, 29), (4347832, 1101276832, 22)]),
  ([], [(4783020, 1101294447, 28)])]

theorem far93_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 29 93 19 14 14 [(0, 14)] far93_4Hard far93_4Cuts 8 10 = true
  := by decide +kernel

theorem far93_4Table : hardAll false 93 0 far93_4Hard = true := by decide +kernel

theorem far93_4Codes : codes false 93 0 far93_4Cuts = true := by decide +kernel

def far93_5Hard : List Nat := []

def far93_5Cuts : Marks := [([], [(5429707, 1101319577, 20), (5556027, 1101324348, 12), (5667085, 1101328507, 6), (5687421, 1101329264, 4), (5763498, 1101332091, 0)]),
  ([], [])]

theorem far93_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 29 93 19 14 14 [(0, 14)] far93_5Hard far93_5Cuts 10 12 =
  true := by decide +kernel

theorem far93_5Table : hardAll false 93 0 far93_5Hard = true := by decide +kernel

theorem far93_5Codes : codes false 93 0 far93_5Cuts = true := by decide +kernel

def far93_6Hard : List Nat := []

def far93_6Cuts : Marks := [([], [(6772855, 1101368210, 2)]),
  ([], [(6893196, 1101372356, 27)])]

theorem far93_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 29 93 19 14 14 [(0, 14)] far93_6Hard far93_6Cuts 12 14 =
  true := by decide +kernel

theorem far93_6Table : hardAll false 93 0 far93_6Hard = true := by decide +kernel

theorem far93_6Codes : codes false 93 0 far93_6Cuts = true := by decide +kernel

def far93_7Hard : List Nat := []

def far93_7Cuts : Marks := [([], [(7511595, 1101393153, 21)]),
  ([], [])]

theorem far93_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 29 93 19 14 14 [(0, 14)] far93_7Hard far93_7Cuts 14 16 =
  true := by decide +kernel

theorem far93_7Table : hardAll false 93 0 far93_7Hard = true := by decide +kernel

theorem far93_7Codes : codes false 93 0 far93_7Cuts = true := by decide +kernel

def far94_0Hard : List Nat := []

def far94_0Cuts : Marks := [([], []),
  ([], [])]

theorem far94_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 30 94 19 14 14 [(0, 14)] far94_0Hard far94_0Cuts 0 2 = true
  := by decide +kernel

theorem far94_0Table : hardAll false 94 0 far94_0Hard = true := by decide +kernel

theorem far94_0Codes : codes false 94 0 far94_0Cuts = true := by decide +kernel

def far94_1Hard : List Nat := []

def far94_1Cuts : Marks := [([], []),
  ([], [])]

theorem far94_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 30 94 19 14 14 [(0, 14)] far94_1Hard far94_1Cuts 2 4 = true
  := by decide +kernel

theorem far94_1Table : hardAll false 94 0 far94_1Hard = true := by decide +kernel

theorem far94_1Codes : codes false 94 0 far94_1Cuts = true := by decide +kernel

def far94_2Hard : List Nat := []

def far94_2Cuts : Marks := [([], [(2336514, 1101550128, 17), (2482930, 1101557236, 8)]),
  ([], [])]

theorem far94_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 30 94 19 14 14 [(0, 14)] far94_2Hard far94_2Cuts 4 6 = true
  := by decide +kernel

theorem far94_2Table : hardAll false 94 0 far94_2Hard = true := by decide +kernel

theorem far94_2Codes : codes false 94 0 far94_2Cuts = true := by decide +kernel

def far94_3Hard : List Nat := []

def far94_3Cuts : Marks := [([], []),
  ([], [(3747707, 1101614937, 27)])]

theorem far94_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 30 94 19 14 14 [(0, 14)] far94_3Hard far94_3Cuts 6 8 = true
  := by decide +kernel

theorem far94_3Table : hardAll false 94 0 far94_3Hard = true := by decide +kernel

theorem far94_3Codes : codes false 94 0 far94_3Cuts = true := by decide +kernel

def far94_4Hard : List Nat := []

def far94_4Cuts : Marks := [([], []),
  ([], [(4824746, 1101659514, 25)])]

theorem far94_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 30 94 19 14 14 [(0, 14)] far94_4Hard far94_4Cuts 8 10 = true
  := by decide +kernel

theorem far94_4Table : hardAll false 94 0 far94_4Hard = true := by decide +kernel

theorem far94_4Codes : codes false 94 0 far94_4Cuts = true := by decide +kernel

end AsIf.Digamma
