import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades far64, far65, far66, far67, far68, far69, far70. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def far64_3Hard : List Nat := []

def far64_3Cuts : Marks := [([], [(3306442, 3179938890, 22), (3350540, 3179143931, 19)])]

theorem far64_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 8 3 64 19 14 14 [(0, 14)] far64_3Hard far64_3Cuts 6 7 = true
  := by decide +kernel

theorem far64_3Table : hardAll false 64 0 far64_3Hard = true := by decide +kernel

theorem far64_3Codes : codes false 64 0 far64_3Cuts = true := by decide +kernel

def far64_4Hard : List Nat := [3872451, 4183942]

def far64_4Cuts : Marks := [([(14, .cols .cell (.cols .cell .cell)), (18, .cols .cell .cell), (19, .cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) .cell)),
  (20, .cols (.cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))) (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols
  (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)))) (.cols (.cols (.cols (.cols
  .cell (.cols .cell .cell)) .cell) (.cols (.cols (.cols .cell .cell) (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) (.cols
  .cell (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols .cell .cell)))))) (.cols (.cols (.cols (.cols (.cols .cell .gone) (.cols .gone
  (.cols .cell .cell))) (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) .cell))) (.cols .cell .cell)) (.cols (.cols (.cols .cell
  .cell) .cell) (.cols .cell .cell))))) (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) (.cols (.cols (.cols .cell (.cols
  (.cols (.cols .cell .cell) .cell) .cell)) (.cols .cell .cell)) (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols .cell (.cols .cell
  .cell))))))) (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell)))) (.cols
  .cell .cell)) (.cols (.cols .cell (.cols .cell (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)))) (.cols .cell .cell))) (.cols .cell
  .cell)))) (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)) (.cols .cell (.cols .cell .cell)))), (21, .cols .cell (.cols (.cols
  .cell .cell) (.cols (.cols .cell .cell) (.cols .cell .cell)))), (22, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols .cell .cell)),
  (24, .cols (.cols .cell (.cols .cell .cell)) .cell), (28, .cols (.cols (.cols .cell (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell))
  .cell) (.cols .cell .cell))], [(3740916, 3162138178, 27), (3865159, 3126630758, 20), (3871240, 3104997618, 19), (3872305, 3079496154, 19), (3872404,
  3065402275, 19), (3872444, 3042704725, 19), (3872450, 3020474658, 19), (3872452, 870178938, 19), (3872453, 879414507, 19), (3872509, 920655980, 19),
  (3872878, 944671472, 19), (3877080, 973861116, 19), (3878672, 977014265, 19), (3883408, 983929192, 18), (3901119, 995648427, 17), (3974733,
  1010843018, 13), (4007503, 1014850080, 11), (4068659, 1018656020, 7), (4180535, 1024404590, 0)])]

theorem far64_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 8 3 64 19 14 14 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0,
  5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] far64_4Hard far64_4Cuts 7 8 = true := by decide +kernel

theorem far64_4Table : hardAll false 64 0 far64_4Hard = true := by decide +kernel

theorem far64_4Codes : codes false 64 0 far64_4Cuts = true := by decide +kernel

def far64_5Hard : List Nat := []

def far64_5Cuts : Marks := [([], [(4711747, 1035842587, 0)]),
  ([], [(4990116, 1039735461, 15), (4992026, 1039761802, 15), (5238144, 1041651454, 0)])]

theorem far64_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 8 3 64 19 14 14 [(0, 14)] far64_5Hard far64_5Cuts 8 10 = true
  := by decide +kernel

theorem far64_5Table : hardAll false 64 0 far64_5Hard = true := by decide +kernel

theorem far64_5Codes : codes false 64 0 far64_5Cuts = true := by decide +kernel

def far64_6Hard : List Nat := []

def far64_6Cuts : Marks := [([], []),
  ([], [(5806043, 1045374219, 29), (5978721, 1046468011, 19), (6083221, 1047121720, 12), (6199197, 1047840124, 5)])]

theorem far64_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 8 3 64 19 14 14 [(0, 14)] far64_6Hard far64_6Cuts 10 12 = true
  := by decide +kernel

theorem far64_6Table : hardAll false 64 0 far64_6Hard = true := by decide +kernel

theorem far64_6Codes : codes false 64 0 far64_6Cuts = true := by decide +kernel

def far64_7Hard : List Nat := []

def far64_7Cuts : Marks := [([], [(6611864, 1049456979, 12)]),
  ([], [(6896163, 1050292049, 27)])]

theorem far64_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 8 3 64 19 14 14 [(0, 14)] far64_7Hard far64_7Cuts 12 14 = true
  := by decide +kernel

theorem far64_7Table : hardAll false 64 0 far64_7Hard = true := by decide +kernel

theorem far64_7Codes : codes false 64 0 far64_7Cuts = true := by decide +kernel

def far64_8Hard : List Nat := []

def far64_8Cuts : Marks := [([], [(7561145, 1052170300, 18)]),
  ([], [(8039109, 1053460092, 21), (8190165, 1053857919, 12)])]

theorem far64_8Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 8 3 64 19 14 14 [(0, 14)] far64_8Hard far64_8Cuts 14 16 = true
  := by decide +kernel

theorem far64_8Table : hardAll false 64 0 far64_8Hard = true := by decide +kernel

theorem far64_8Codes : codes false 64 0 far64_8Cuts = true := by decide +kernel

def far65_0Hard : List Nat := []

def far65_0Cuts : Marks := [([], [(465595, 1056695959, 3)]),
  ([], [])]

theorem far65_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 8 3 65 19 14 14 [(0, 14)] far65_0Hard far65_0Cuts 0 2 = true
  := by decide +kernel

theorem far65_0Table : hardAll false 65 0 far65_0Hard = true := by decide +kernel

theorem far65_0Codes : codes false 65 0 far65_0Cuts = true := by decide +kernel

def far65_1Hard : List Nat := []

def far65_1Cuts : Marks := [([], [(1184681, 1058482505, 23)]),
  ([], [(1734408, 1059646276, 22), (1913388, 1060008714, 11)])]

theorem far65_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 8 3 65 19 14 14 [(0, 14)] far65_1Hard far65_1Cuts 2 4 = true
  := by decide +kernel

theorem far65_1Table : hardAll false 65 0 far65_1Hard = true := by decide +kernel

theorem far65_1Codes : codes false 65 0 far65_1Cuts = true := by decide +kernel

def far65_2Hard : List Nat := []

def far65_2Cuts : Marks := [([], []),
  ([], [(2685126, 1061488987, 28)])]

theorem far65_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 8 3 65 19 14 14 [(0, 14)] far65_2Hard far65_2Cuts 4 6 = true
  := by decide +kernel

theorem far65_2Table : hardAll false 65 0 far65_2Hard = true := by decide +kernel

theorem far65_2Codes : codes false 65 0 far65_2Cuts = true := by decide +kernel

def far65_3Hard : List Nat := []

def far65_3Cuts : Marks := [([], []),
  ([], [(3832109, 1063475720, 22), (3884264, 1063560770, 18)])]

theorem far65_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 8 3 65 19 14 14 [(0, 14)] far65_3Hard far65_3Cuts 6 8 = true
  := by decide +kernel

theorem far65_3Table : hardAll false 65 0 far65_3Hard = true := by decide +kernel

theorem far65_3Codes : codes false 65 0 far65_3Cuts = true := by decide +kernel

def far65_4Hard : List Nat := []

def far65_4Cuts : Marks := [([], []),
  ([], [(4745984, 1064907625, 30)])]

theorem far65_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 8 3 65 19 14 14 [(0, 14)] far65_4Hard far65_4Cuts 8 10 = true
  := by decide +kernel

theorem far65_4Table : hardAll false 65 0 far65_4Hard = true := by decide +kernel

theorem far65_4Codes : codes false 65 0 far65_4Cuts = true := by decide +kernel

def far65_5Hard : List Nat := []

def far65_5Cuts : Marks := [([], []),
  ([], [])]

theorem far65_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 8 3 65 19 14 14 [(0, 14)] far65_5Hard far65_5Cuts 10 12 = true
  := by decide +kernel

theorem far65_5Table : hardAll false 65 0 far65_5Hard = true := by decide +kernel

theorem far65_5Codes : codes false 65 0 far65_5Cuts = true := by decide +kernel

def far65_6Hard : List Nat := []

def far65_6Cuts : Marks := [([], [(6526529, 1066372465, 17), (6596799, 1066417933, 13)]),
  ([], [(6824651, 1066563709, 31), (7102431, 1066738093, 14)])]

theorem far65_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 8 3 65 19 14 14 [(0, 14)] far65_6Hard far65_6Cuts 12 14 = true
  := by decide +kernel

theorem far65_6Table : hardAll false 65 0 far65_6Hard = true := by decide +kernel

theorem far65_6Codes : codes false 65 0 far65_6Cuts = true := by decide +kernel

def far65_7Hard : List Nat := []

def far65_7Cuts : Marks := [([], [(7489229, 1066975074, 22)]),
  ([], [(8082294, 1067325994, 18)])]

theorem far65_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 8 3 65 19 14 14 [(0, 14)] far65_7Hard far65_7Cuts 14 16 = true
  := by decide +kernel

theorem far65_7Table : hardAll false 65 0 far65_7Hard = true := by decide +kernel

theorem far65_7Codes : codes false 65 0 far65_7Cuts = true := by decide +kernel

def far66_0Hard : List Nat := []

def far66_0Cuts : Marks := [([], [(238025, 1067767680, 17), (396436, 1067940169, 7)]),
  ([], [])]

theorem far66_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 8 3 66 19 14 14 [(0, 14)] far66_0Hard far66_0Cuts 0 2 = true
  := by decide +kernel

theorem far66_0Table : hardAll false 66 0 far66_0Hard = true := by decide +kernel

theorem far66_0Codes : codes false 66 0 far66_0Cuts = true := by decide +kernel

def far66_1Hard : List Nat := []

def far66_1Cuts : Marks := [([], [(1125762, 1068691746, 27), (1184496, 1068749455, 23), (1510322, 1069062611, 3)]),
  ([], [(2006264, 1069517990, 5)])]

theorem far66_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 8 3 66 19 14 14 [(0, 14)] far66_1Hard far66_1Cuts 2 4 = true
  := by decide +kernel

theorem far66_1Table : hardAll false 66 0 far66_1Hard = true := by decide +kernel

theorem far66_1Codes : codes false 66 0 far66_1Cuts = true := by decide +kernel

def far66_2Hard : List Nat := []

def far66_2Cuts : Marks := [([], [(2420464, 1069880308, 12), (2435430, 1069893111, 11)]),
  ([], [])]

theorem far66_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 8 3 66 19 14 14 [(0, 14)] far66_2Hard far66_2Cuts 4 6 = true
  := by decide +kernel

theorem far66_2Table : hardAll false 66 0 far66_2Hard = true := by decide +kernel

theorem far66_2Codes : codes false 66 0 far66_2Cuts = true := by decide +kernel

def far66_3Hard : List Nat := []

def far66_3Cuts : Marks := [([], [(3615351, 1070845807, 3)]),
  ([], [(4177000, 1071264001, 1)])]

theorem far66_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 8 3 66 19 14 14 [(0, 14)] far66_3Hard far66_3Cuts 6 8 = true
  := by decide +kernel

theorem far66_3Table : hardAll false 66 0 far66_3Hard = true := by decide +kernel

theorem far66_3Codes : codes false 66 0 far66_3Cuts = true := by decide +kernel

def far66_4Hard : List Nat := []

def far66_4Cuts : Marks := [([], [(4248702, 1071315923, 28), (4283109, 1071340724, 26), (4307322, 1071358135, 25), (4344142, 1071384541, 22), (4446448, 1071457479, 16),
  (4612846, 1071574775, 6)]),
  ([], [(4963579, 1071816782, 17)])]

theorem far66_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 8 3 66 19 14 14 [(0, 14)] far66_4Hard far66_4Cuts 8 10 = true
  := by decide +kernel

theorem far66_4Table : hardAll false 66 0 far66_4Hard = true := by decide +kernel

theorem far66_4Codes : codes false 66 0 far66_4Cuts = true := by decide +kernel

def far66_5Hard : List Nat := []

def far66_5Cuts : Marks := [([], []),
  ([], [(5784271, 1072357240, 30), (6248617, 1072648309, 2)])]

theorem far66_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 8 3 66 19 14 14 [(0, 14)] far66_5Hard far66_5Cuts 10 12 = true
  := by decide +kernel

theorem far66_5Table : hardAll false 66 0 far66_5Hard = true := by decide +kernel

theorem far66_5Codes : codes false 66 0 far66_5Cuts = true := by decide +kernel

def far66_6Hard : List Nat := []

def far66_6Cuts : Marks := [([], [(6382714, 1072730525, 26)]),
  ([], [(7032363, 1073117821, 18), (7188589, 1073208353, 9)])]

theorem far66_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 8 3 66 19 14 14 [(0, 14)] far66_6Hard far66_6Cuts 12 14 = true
  := by decide +kernel

theorem far66_6Table : hardAll false 66 0 far66_6Hard = true := by decide +kernel

theorem far66_6Codes : codes false 66 0 far66_6Cuts = true := by decide +kernel

def far66_7Hard : List Nat := []

def far66_7Cuts : Marks := [([], [(7340083, 1073295222, 31), (7489365, 1073379954, 22), (7571505, 1073426214, 17), (7660160, 1073475858, 12)]),
  ([], [(7891300, 1073603929, 30)])]

theorem far66_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 8 3 66 19 14 14 [(0, 14)] far66_7Hard far66_7Cuts 14 16 = true
  := by decide +kernel

theorem far66_7Table : hardAll false 66 0 far66_7Hard = true := by decide +kernel

theorem far66_7Codes : codes false 66 0 far66_7Cuts = true := by decide +kernel

def far67_0Hard : List Nat := []

def far67_0Cuts : Marks := [([], []),
  ([], [(872667, 1074248207, 10)])]

theorem far67_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 3 67 19 14 14 [(0, 14)] far67_0Hard far67_0Cuts 0 2 = true
  := by decide +kernel

theorem far67_0Table : hardAll false 67 0 far67_0Hard = true := by decide +kernel

theorem far67_0Codes : codes false 67 0 far67_0Cuts = true := by decide +kernel

def far67_1Hard : List Nat := []

def far67_1Cuts : Marks := [([], []),
  ([], [(1979678, 1074748040, 7)])]

theorem far67_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 3 67 19 14 14 [(0, 14)] far67_1Hard far67_1Cuts 2 4 = true
  := by decide +kernel

theorem far67_1Table : hardAll false 67 0 far67_1Hard = true := by decide +kernel

theorem far67_1Codes : codes false 67 0 far67_1Cuts = true := by decide +kernel

def far67_2Hard : List Nat := []

def far67_2Cuts : Marks := [([], []),
  ([], [])]

theorem far67_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 3 67 19 14 14 [(0, 14)] far67_2Hard far67_2Cuts 4 6 = true
  := by decide +kernel

theorem far67_2Table : hardAll false 67 0 far67_2Hard = true := by decide +kernel

theorem far67_2Codes : codes false 67 0 far67_2Cuts = true := by decide +kernel

def far67_3Hard : List Nat := []

def far67_3Cuts : Marks := [([], []),
  ([], [(3914094, 1075499931, 17), (4019991, 1075537447, 10)])]

theorem far67_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 3 67 19 14 14 [(0, 14)] far67_3Hard far67_3Cuts 6 8 = true
  := by decide +kernel

theorem far67_3Table : hardAll false 67 0 far67_3Hard = true := by decide +kernel

theorem far67_3Codes : codes false 67 0 far67_3Cuts = true := by decide +kernel

def far67_4Hard : List Nat := []

def far67_4Cuts : Marks := [([], []),
  ([], [])]

theorem far67_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 3 67 19 14 14 [(0, 14)] far67_4Hard far67_4Cuts 8 10 = true
  := by decide +kernel

theorem far67_4Table : hardAll false 67 0 far67_4Hard = true := by decide +kernel

theorem far67_4Codes : codes false 67 0 far67_4Cuts = true := by decide +kernel

def far67_5Hard : List Nat := []

def far67_5Cuts : Marks := [([], [(5737692, 1076103352, 1)]),
  ([], [])]

theorem far67_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 3 67 19 14 14 [(0, 14)] far67_5Hard far67_5Cuts 10 12 = true
  := by decide +kernel

theorem far67_5Table : hardAll false 67 0 far67_5Hard = true := by decide +kernel

theorem far67_5Codes : codes false 67 0 far67_5Cuts = true := by decide +kernel

def far67_6Hard : List Nat := []

def far67_6Cuts : Marks := [([], [(6395859, 1076301452, 25)]),
  ([], [])]

theorem far67_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 3 67 19 14 14 [(0, 14)] far67_6Hard far67_6Cuts 12 14 = true
  := by decide +kernel

theorem far67_6Table : hardAll false 67 0 far67_6Hard = true := by decide +kernel

theorem far67_6Codes : codes false 67 0 far67_6Cuts = true := by decide +kernel

def far67_7Hard : List Nat := []

def far67_7Cuts : Marks := [([], [(7453323, 1076601363, 25), (7606464, 1076643073, 15)]),
  ([], [(8269986, 1076819145, 7), (8385431, 1076849039, 0)])]

theorem far67_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 3 67 19 14 14 [(0, 14)] far67_7Hard far67_7Cuts 14 16 = true
  := by decide +kernel

theorem far67_7Table : hardAll false 67 0 far67_7Hard = true := by decide +kernel

theorem far67_7Codes : codes false 67 0 far67_7Cuts = true := by decide +kernel

def far68_0Hard : List Nat := []

def far68_0Cuts : Marks := [([], [(138216, 1076920572, 23), (371713, 1077037391, 9)]),
  ([], [(584146, 1077140916, 28), (806299, 1077246515, 14)])]

theorem far68_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 4 68 19 14 14 [(0, 14)] far68_0Hard far68_0Cuts 0 2 = true
  := by decide +kernel

theorem far68_0Table : hardAll false 68 0 far68_0Hard = true := by decide +kernel

theorem far68_0Codes : codes false 68 0 far68_0Cuts = true := by decide +kernel

def far68_1Hard : List Nat := []

def far68_1Cuts : Marks := [([], [(1084552, 1077375136, 29)]),
  ([], [(1580923, 1077595227, 31)])]

theorem far68_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 4 68 19 14 14 [(0, 14)] far68_1Hard far68_1Cuts 2 4 = true
  := by decide +kernel

theorem far68_1Table : hardAll false 68 0 far68_1Hard = true := by decide +kernel

theorem far68_1Codes : codes false 68 0 far68_1Cuts = true := by decide +kernel

def far68_2Hard : List Nat := []

def far68_2Cuts : Marks := [([], [(2162597, 1077839254, 28), (2215927, 1077860933, 24)]),
  ([], [])]

theorem far68_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 4 68 19 14 14 [(0, 14)] far68_2Hard far68_2Cuts 4 6 = true
  := by decide +kernel

theorem far68_2Table : hardAll false 68 0 far68_2Hard = true := by decide +kernel

theorem far68_2Codes : codes false 68 0 far68_2Cuts = true := by decide +kernel

def far68_3Hard : List Nat := []

def far68_3Cuts : Marks := [([], []),
  ([], [])]

theorem far68_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 4 68 19 14 14 [(0, 14)] far68_3Hard far68_3Cuts 6 8 = true
  := by decide +kernel

theorem far68_3Table : hardAll false 68 0 far68_3Hard = true := by decide +kernel

theorem far68_3Codes : codes false 68 0 far68_3Cuts = true := by decide +kernel

def far68_4Hard : List Nat := []

def far68_4Cuts : Marks := [([], [(4417372, 1078670199, 18)]),
  ([], [(5083901, 1078887318, 9), (5204231, 1078925346, 2), (5215956, 1078929032, 1)])]

theorem far68_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 4 68 19 14 14 [(0, 14)] far68_4Hard far68_4Cuts 8 10 = true
  := by decide +kernel

theorem far68_4Table : hardAll false 68 0 far68_4Hard = true := by decide +kernel

theorem far68_4Codes : codes false 68 0 far68_4Cuts = true := by decide +kernel

def far68_5Hard : List Nat := []

def far68_5Cuts : Marks := [([], []),
  ([], [(5918606, 1079144270, 22), (6242703, 1079239946, 2)])]

theorem far68_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 4 68 19 14 14 [(0, 14)] far68_5Hard far68_5Cuts 10 12 = true
  := by decide +kernel

theorem far68_5Table : hardAll false 68 0 far68_5Hard = true := by decide +kernel

theorem far68_5Codes : codes false 68 0 far68_5Cuts = true := by decide +kernel

def far68_6Hard : List Nat := []

def far68_6Cuts : Marks := [([], [(6700523, 1079371483, 7), (6813155, 1079403220, 0)]),
  ([], [(6889453, 1079424584, 27), (6948226, 1079440968, 23), (7021204, 1079461222, 19), (7070923, 1079474964, 16)])]

theorem far68_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 4 68 19 14 14 [(0, 14)] far68_6Hard far68_6Cuts 12 14 = true
  := by decide +kernel

theorem far68_6Table : hardAll false 68 0 far68_6Hard = true := by decide +kernel

theorem far68_6Codes : codes false 68 0 far68_6Cuts = true := by decide +kernel

def far68_7Hard : List Nat := []

def far68_7Cuts : Marks := [([], [(7345923, 1079550175, 31), (7422839, 1079570972, 26)]),
  ([], [(8031315, 1079731960, 21)])]

theorem far68_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 4 68 19 14 14 [(0, 14)] far68_7Hard far68_7Cuts 14 16 = true
  := by decide +kernel

theorem far68_7Table : hardAll false 68 0 far68_7Hard = true := by decide +kernel

theorem far68_7Codes : codes false 68 0 far68_7Cuts = true := by decide +kernel

def far69_0Hard : List Nat := []

def far69_0Cuts : Marks := [([], []),
  ([], [(811074, 1080216634, 14), (855105, 1080236949, 11)])]

theorem far69_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 5 69 19 14 14 [(0, 14)] far69_0Hard far69_0Cuts 0 2 = true
  := by decide +kernel

theorem far69_0Table : hardAll false 69 0 far69_0Hard = true := by decide +kernel

theorem far69_0Codes : codes false 69 0 far69_0Cuts = true := by decide +kernel

def far69_1Hard : List Nat := []

def far69_1Cuts : Marks := [([], [(1343654, 1080455980, 13), (1406580, 1080483377, 10), (1490959, 1080519837, 4)]),
  ([], [])]

theorem far69_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 5 69 19 14 14 [(0, 14)] far69_1Hard far69_1Cuts 2 4 = true
  := by decide +kernel

theorem far69_1Table : hardAll false 69 0 far69_1Hard = true := by decide +kernel

theorem far69_1Codes : codes false 69 0 far69_1Cuts = true := by decide +kernel

def far69_2Hard : List Nat := []

def far69_2Cuts : Marks := [([], [(2331738, 1080866807, 17), (2499247, 1080932634, 7)]),
  ([], [(2624359, 1080981134, 31), (3001522, 1081124037, 8)])]

theorem far69_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 5 69 19 14 14 [(0, 14)] far69_2Hard far69_2Cuts 4 6 = true
  := by decide +kernel

theorem far69_2Table : hardAll false 69 0 far69_2Hard = true := by decide +kernel

theorem far69_2Codes : codes false 69 0 far69_2Cuts = true := by decide +kernel

def far69_3Hard : List Nat := []

def far69_3Cuts : Marks := [([], [(3246982, 1081214492, 25), (3425201, 1081278966, 14)]),
  ([], [(3684278, 1081370958, 31), (3740584, 1081390687, 27), (3851164, 1081429166, 20), (4068115, 1081503646, 7)])]

theorem far69_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 5 69 19 14 14 [(0, 14)] far69_3Hard far69_3Cuts 6 8 = true
  := by decide +kernel

theorem far69_3Table : hardAll false 69 0 far69_3Hard = true := by decide +kernel

theorem far69_3Codes : codes false 69 0 far69_3Cuts = true := by decide +kernel

def far69_4Hard : List Nat := []

def far69_4Cuts : Marks := [([], [(4573101, 1081672055, 8), (4618822, 1081686975, 6), (4641782, 1081694447, 4)]),
  ([], [])]

theorem far69_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 5 69 19 14 14 [(0, 14)] far69_4Hard far69_4Cuts 8 10 = true
  := by decide +kernel

theorem far69_4Table : hardAll false 69 0 far69_4Hard = true := by decide +kernel

theorem far69_4Codes : codes false 69 0 far69_4Cuts = true := by decide +kernel

def far69_5Hard : List Nat := []

def far69_5Cuts : Marks := [([], [(5299044, 1081902886, 28), (5606199, 1081996854, 9), (5666310, 1082015000, 6)]),
  ([(15, .cols .cell (.cols .cell (.cols .cell .cell)))], [(5876507, 1082077843, 25), (5914314, 1082089048, 23)])]

theorem far69_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 5 69 19 14 14 [(0, 11), (0, 12), (0, 13), (0, 14)]
  far69_5Hard far69_5Cuts 10 12 = true := by decide +kernel

theorem far69_5Table : hardAll false 69 0 far69_5Hard = true := by decide +kernel

theorem far69_5Codes : codes false 69 0 far69_5Cuts = true := by decide +kernel

def far69_6Hard : List Nat := []

def far69_6Cuts : Marks := [([], [(6448131, 1082187281, 22)]),
  ([], [])]

theorem far69_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 5 69 19 14 14 [(0, 14)] far69_6Hard far69_6Cuts 12 14 = true
  := by decide +kernel

theorem far69_6Table : hardAll false 69 0 far69_6Hard = true := by decide +kernel

theorem far69_6Codes : codes false 69 0 far69_6Cuts = true := by decide +kernel

def far69_7Hard : List Nat := []

def far69_7Cuts : Marks := [([], [(7727581, 1082362231, 8)]),
  ([], [])]

theorem far69_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 5 69 19 14 14 [(0, 14)] far69_7Hard far69_7Cuts 14 16 = true
  := by decide +kernel

theorem far69_7Table : hardAll false 69 0 far69_7Hard = true := by decide +kernel

theorem far69_7Codes : codes false 69 0 far69_7Cuts = true := by decide +kernel

def far70_0Hard : List Nat := []

def far70_0Cuts : Marks := [([], [(172491, 1082490225, 21)]),
  ([], [(671897, 1082610014, 22), (760231, 1082630509, 17)])]

theorem far70_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 6 70 19 14 14 [(0, 14)] far70_0Hard far70_0Cuts 0 2 = true
  := by decide +kernel

theorem far70_0Table : hardAll false 70 0 far70_0Hard = true := by decide +kernel

theorem far70_0Codes : codes false 70 0 far70_0Cuts = true := by decide +kernel

def far70_1Hard : List Nat := []

def far70_1Cuts : Marks := [([], [(1500534, 1082794818, 4)]),
  ([], [(1627895, 1082821833, 28), (1839518, 1082865964, 15), (1902760, 1082878973, 11)])]

theorem far70_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 6 70 19 14 14 [(0, 14)] far70_1Hard far70_1Cuts 2 4 = true
  := by decide +kernel

theorem far70_1Table : hardAll false 70 0 far70_1Hard = true := by decide +kernel

theorem far70_1Codes : codes false 70 0 far70_1Cuts = true := by decide +kernel

def far70_2Hard : List Nat := []

def far70_2Cuts : Marks := [([], []),
  ([], [])]

theorem far70_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 6 70 19 14 14 [(0, 14)] far70_2Hard far70_2Cuts 4 6 = true
  := by decide +kernel

theorem far70_2Table : hardAll false 70 0 far70_2Hard = true := by decide +kernel

theorem far70_2Codes : codes false 70 0 far70_2Cuts = true := by decide +kernel

def far70_3Hard : List Nat := []

def far70_3Cuts : Marks := [([], [(3148079, 1083119972, 31), (3456106, 1083175541, 13)]),
  ([], [(3835632, 1083242046, 21)])]

theorem far70_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 6 70 19 14 14 [(0, 14)] far70_3Hard far70_3Cuts 6 8 = true
  := by decide +kernel

theorem far70_3Table : hardAll false 70 0 far70_3Hard = true := by decide +kernel

theorem far70_3Codes : codes false 70 0 far70_3Cuts = true := by decide +kernel

def far70_4Hard : List Nat := []

def far70_4Cuts : Marks := [([], [(4343482, 1083327859, 22), (4377151, 1083333426, 20)]),
  ([], [(4806290, 1083403117, 26), (4889027, 1083416292, 21), (5164913, 1083459632, 4)])]

theorem far70_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 6 70 19 14 14 [(0, 14)] far70_4Hard far70_4Cuts 8 10 = true
  := by decide +kernel

theorem far70_4Table : hardAll false 70 0 far70_4Hard = true := by decide +kernel

theorem far70_4Codes : codes false 70 0 far70_4Cuts = true := by decide +kernel

end AsIf.Digamma
