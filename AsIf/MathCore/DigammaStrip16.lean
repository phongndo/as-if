import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades far70, far71, far72, far73, far74, far75, far76, far77, far78. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def far70_5Hard : List Nat := []

def far70_5Cuts : Marks := [([], [(5452674, 1083503903, 19), (5695598, 1083540561, 4)]),
  ([], [(5796921, 1083555665, 30), (5844259, 1083562684, 27), (6128668, 1083604367, 9)])]

theorem far70_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 6 70 19 14 14 [(0, 14)] far70_5Hard far70_5Cuts 10 12 = true
  := by decide +kernel

theorem far70_5Table : hardAll false 70 0 far70_5Hard = true := by decide +kernel

theorem far70_5Codes : codes false 70 0 far70_5Cuts = true := by decide +kernel

def far70_6Hard : List Nat := []

def far70_6Cuts : Marks := [([], [(6438806, 1083648896, 23)]),
  ([], [(7131860, 1083745113, 12)])]

theorem far70_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 6 70 19 14 14 [(0, 14)] far70_6Hard far70_6Cuts 12 14 = true
  := by decide +kernel

theorem far70_6Table : hardAll false 70 0 far70_6Hard = true := by decide +kernel

theorem far70_6Codes : codes false 70 0 far70_6Cuts = true := by decide +kernel

def far70_7Hard : List Nat := []

def far70_7Cuts : Marks := [([], [(7436668, 1083786071, 26), (7517124, 1083796750, 21)]),
  ([], [])]

theorem far70_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 6 70 19 14 14 [(0, 14)] far70_7Hard far70_7Cuts 14 16 = true
  := by decide +kernel

theorem far70_7Table : hardAll false 70 0 far70_7Hard = true := by decide +kernel

theorem far70_7Codes : codes false 70 0 far70_7Cuts = true := by decide +kernel

def far71_0Hard : List Nat := []

def far71_0Cuts : Marks := [([], []),
  ([(30, .cols .cell .cell)], [(842872, 1084110608, 12), (1013224, 1084149090, 2)])]

theorem far71_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 7 71 19 14 14 [(0, 13), (0, 14)] far71_0Hard far71_0Cuts 0 2
  = true := by decide +kernel

theorem far71_0Table : hardAll false 71 0 far71_0Hard = true := by decide +kernel

theorem far71_0Codes : codes false 71 0 far71_0Cuts = true := by decide +kernel

def far71_1Hard : List Nat := []

def far71_1Cuts : Marks := [([], [(1228315, 1084196690, 21), (1259598, 1084203524, 19)]),
  ([], [])]

theorem far71_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 7 71 19 14 14 [(0, 14)] far71_1Hard far71_1Cuts 2 4 = true
  := by decide +kernel

theorem far71_1Table : hardAll false 71 0 far71_1Hard = true := by decide +kernel

theorem far71_1Codes : codes false 71 0 far71_1Cuts = true := by decide +kernel

def far71_2Hard : List Nat := []

def far71_2Cuts : Marks := [([], [(2510817, 1084460066, 6)]),
  ([], [])]

theorem far71_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 7 71 19 14 14 [(0, 14)] far71_2Hard far71_2Cuts 4 6 = true
  := by decide +kernel

theorem far71_2Table : hardAll false 71 0 far71_2Hard = true := by decide +kernel

theorem far71_2Codes : codes false 71 0 far71_2Cuts = true := by decide +kernel

def far71_3Hard : List Nat := []

def far71_3Cuts : Marks := [([], [(3407611, 1084626366, 16), (3639459, 1084667298, 1)]),
  ([], [(3747198, 1084686050, 27)])]

theorem far71_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 7 71 19 14 14 [(0, 14)] far71_3Hard far71_3Cuts 6 8 = true
  := by decide +kernel

theorem far71_3Table : hardAll false 71 0 far71_3Hard = true := by decide +kernel

theorem far71_3Codes : codes false 71 0 far71_3Cuts = true := by decide +kernel

def far71_4Hard : List Nat := []

def far71_4Cuts : Marks := [([], [(4717918, 1084847845, 0)]),
  ([], [])]

theorem far71_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 7 71 19 14 14 [(0, 14)] far71_4Hard far71_4Cuts 8 10 = true
  := by decide +kernel

theorem far71_4Table : hardAll false 71 0 far71_4Hard = true := by decide +kernel

theorem far71_4Codes : codes false 71 0 far71_4Cuts = true := by decide +kernel

def far71_5Hard : List Nat := []

def far71_5Cuts : Marks := [([], []),
  ([], [(5897170, 1085028957, 24)])]

theorem far71_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 7 71 19 14 14 [(0, 14)] far71_5Hard far71_5Cuts 10 12 = true
  := by decide +kernel

theorem far71_5Table : hardAll false 71 0 far71_5Hard = true := by decide +kernel

theorem far71_5Codes : codes false 71 0 far71_5Cuts = true := by decide +kernel

def far71_6Hard : List Nat := []

def far71_6Cuts : Marks := [([], [(6412763, 1085103481, 24)]),
  ([], [(6936525, 1085176566, 24), (7221857, 1085215335, 7)])]

theorem far71_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 7 71 19 14 14 [(0, 14)] far71_6Hard far71_6Cuts 12 14 = true
  := by decide +kernel

theorem far71_6Table : hardAll false 71 0 far71_6Hard = true := by decide +kernel

theorem far71_6Codes : codes false 71 0 far71_6Cuts = true := by decide +kernel

def far71_7Hard : List Nat := [7806534]

def far71_7Cuts : Marks := [([], []),
  ([], [])]

theorem far71_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 7 71 19 14 14 [(0, 14)] far71_7Hard far71_7Cuts 14 16 = true
  := by decide +kernel

theorem far71_7Table : hardAll false 71 0 far71_7Hard = true := by decide +kernel

theorem far71_7Codes : codes false 71 0 far71_7Cuts = true := by decide +kernel

def far72_0Hard : List Nat := []

def far72_0Cuts : Marks := [([], []),
  ([], [(1031331, 1085610427, 1)])]

theorem far72_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 8 72 19 14 14 [(0, 14)] far72_0Hard far72_0Cuts 0 2 = true
  := by decide +kernel

theorem far72_0Table : hardAll false 72 0 far72_0Hard = true := by decide +kernel

theorem far72_0Codes : codes false 72 0 far72_0Cuts = true := by decide +kernel

def far72_1Hard : List Nat := []

def far72_1Cuts : Marks := [([], []),
  ([], [])]

theorem far72_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 8 72 19 14 14 [(0, 14)] far72_1Hard far72_1Cuts 2 4 = true
  := by decide +kernel

theorem far72_1Table : hardAll false 72 0 far72_1Hard = true := by decide +kernel

theorem far72_1Codes : codes false 72 0 far72_1Cuts = true := by decide +kernel

def far72_2Hard : List Nat := []

def far72_2Cuts : Marks := [([], [(2611487, 1085936168, 0)]),
  ([], [(2750603, 1085962563, 24), (3014368, 1086011714, 8), (3040808, 1086016578, 6)])]

theorem far72_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 8 72 19 14 14 [(0, 14)] far72_2Hard far72_2Cuts 4 6 = true
  := by decide +kernel

theorem far72_2Table : hardAll false 72 0 far72_2Hard = true := by decide +kernel

theorem far72_2Codes : codes false 72 0 far72_2Cuts = true := by decide +kernel

def far72_3Hard : List Nat := []

def far72_3Cuts : Marks := [([], [(3263696, 1086057140, 24)]),
  ([], [(4131665, 1086208014, 3)])]

theorem far72_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 8 72 19 14 14 [(0, 14)] far72_3Hard far72_3Cuts 6 8 = true
  := by decide +kernel

theorem far72_3Table : hardAll false 72 0 far72_3Hard = true := by decide +kernel

theorem far72_3Codes : codes false 72 0 far72_3Cuts = true := by decide +kernel

def far72_4Hard : List Nat := []

def far72_4Cuts : Marks := [([], []),
  ([], [])]

theorem far72_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 8 72 19 14 14 [(0, 14)] far72_4Hard far72_4Cuts 8 10 = true
  := by decide +kernel

theorem far72_4Table : hardAll false 72 0 far72_4Hard = true := by decide +kernel

theorem far72_4Codes : codes false 72 0 far72_4Cuts = true := by decide +kernel

def far72_5Hard : List Nat := []

def far72_5Cuts : Marks := [([], [(5306388, 1086396325, 28)]),
  ([], [])]

theorem far72_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 8 72 19 14 14 [(0, 14)] far72_5Hard far72_5Cuts 10 12 = true
  := by decide +kernel

theorem far72_5Table : hardAll false 72 0 far72_5Hard = true := by decide +kernel

theorem far72_5Codes : codes false 72 0 far72_5Cuts = true := by decide +kernel

def far72_6Hard : List Nat := []

def far72_6Cuts : Marks := [([], []),
  ([], [(6848935, 1086620412, 29), (7007919, 1086642203, 20)])]

theorem far72_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 8 72 19 14 14 [(0, 14)] far72_6Hard far72_6Cuts 12 14 = true
  := by decide +kernel

theorem far72_6Table : hardAll false 72 0 far72_6Hard = true := by decide +kernel

theorem far72_6Codes : codes false 72 0 far72_6Cuts = true := by decide +kernel

def far72_7Hard : List Nat := []

def far72_7Cuts : Marks := [([], [(7857347, 1086754941, 0)]),
  ([], [(8268845, 1086807451, 7)])]

theorem far72_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 8 72 19 14 14 [(0, 14)] far72_7Hard far72_7Cuts 14 16 = true
  := by decide +kernel

theorem far72_7Table : hardAll false 72 0 far72_7Hard = true := by decide +kernel

theorem far72_7Codes : codes false 72 0 far72_7Cuts = true := by decide +kernel

def far73_0Hard : List Nat := []

def far73_0Cuts : Marks := [([], []),
  ([], [(589703, 1086965099, 28)])]

theorem far73_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 9 73 19 14 14 [(0, 14)] far73_0Hard far73_0Cuts 0 2 = true
  := by decide +kernel

theorem far73_0Table : hardAll false 73 0 far73_0Hard = true := by decide +kernel

theorem far73_0Codes : codes false 73 0 far73_0Cuts = true := by decide +kernel

def far73_1Hard : List Nat := []

def far73_1Cuts : Marks := [([], [(1148963, 1087091937, 25), (1169747, 1087096505, 24), (1482416, 1087164065, 5)]),
  ([], [])]

theorem far73_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 9 73 19 14 14 [(0, 14)] far73_1Hard far73_1Cuts 2 4 = true
  := by decide +kernel

theorem far73_1Table : hardAll false 73 0 far73_1Hard = true := by decide +kernel

theorem far73_1Codes : codes false 73 0 far73_1Cuts = true := by decide +kernel

def far73_2Hard : List Nat := []

def far73_2Cuts : Marks := [([], [(2589119, 1087387094, 1)]),
  ([], [(2956250, 1087456133, 11)])]

theorem far73_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 9 73 19 14 14 [(0, 14)] far73_2Hard far73_2Cuts 4 6 = true
  := by decide +kernel

theorem far73_2Table : hardAll false 73 0 far73_2Hard = true := by decide +kernel

theorem far73_2Codes : codes false 73 0 far73_2Cuts = true := by decide +kernel

def far73_3Hard : List Nat := []

def far73_3Cuts : Marks := [([], [(3532865, 1087560176, 8)]),
  ([], [(3690723, 1087587783, 30), (4010331, 1087642586, 11)])]

theorem far73_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 9 73 19 14 14 [(0, 14)] far73_3Hard far73_3Cuts 6 8 = true
  := by decide +kernel

theorem far73_3Table : hardAll false 73 0 far73_3Hard = true := by decide +kernel

theorem far73_3Codes : codes false 73 0 far73_3Cuts = true := by decide +kernel

def far73_4Hard : List Nat := []

def far73_4Cuts : Marks := [([], [(4399444, 1087707431, 19), (4468246, 1087718692, 15), (4494489, 1087722970, 13)]),
  ([], [])]

theorem far73_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 9 73 19 14 14 [(0, 14)] far73_4Hard far73_4Cuts 8 10 = true
  := by decide +kernel

theorem far73_4Table : hardAll false 73 0 far73_4Hard = true := by decide +kernel

theorem far73_4Codes : codes false 73 0 far73_4Cuts = true := by decide +kernel

def far73_5Hard : List Nat := []

def far73_5Cuts : Marks := [([], [(5592376, 1087894584, 10)]),
  ([], [(6109089, 1087970738, 11), (6126635, 1087973276, 10)])]

theorem far73_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 9 73 19 14 14 [(0, 14)] far73_5Hard far73_5Cuts 10 12 = true
  := by decide +kernel

theorem far73_5Table : hardAll false 73 0 far73_5Hard = true := by decide +kernel

theorem far73_5Codes : codes false 73 0 far73_5Cuts = true := by decide +kernel

def far73_6Hard : List Nat := []

def far73_6Cuts : Marks := [([], [(6349243, 1088005211, 28), (6394883, 1088011700, 25), (6711430, 1088056155, 6)]),
  ([], [(7077097, 1088106361, 16), (7162434, 1088117908, 10)])]

theorem far73_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 9 73 19 14 14 [(0, 14)] far73_6Hard far73_6Cuts 12 14 = true
  := by decide +kernel

theorem far73_6Table : hardAll false 73 0 far73_6Hard = true := by decide +kernel

theorem far73_6Codes : codes false 73 0 far73_6Cuts = true := by decide +kernel

def far73_7Hard : List Nat := []

def far73_7Cuts : Marks := [([], [(7522322, 1088165913, 20)]),
  ([], [(7889806, 1088213822, 30), (8077199, 1088237838, 19)])]

theorem far73_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 9 73 19 14 14 [(0, 14)] far73_7Hard far73_7Cuts 14 16 = true
  := by decide +kernel

theorem far73_7Table : hardAll false 73 0 far73_7Hard = true := by decide +kernel

theorem far73_7Codes : codes false 73 0 far73_7Cuts = true := by decide +kernel

def far74_0Hard : List Nat := []

def far74_0Cuts : Marks := [([], [(314109, 1088354279, 12)]),
  ([(17, .cols .cell .cell)], [(534308, 1088406707, 31)])]

theorem far74_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 10 74 19 14 14 [(0, 13), (0, 14)] far74_0Hard far74_0Cuts 0
  2 = true := by decide +kernel

theorem far74_0Table : hardAll false 74 0 far74_0Hard = true := by decide +kernel

theorem far74_0Codes : codes false 74 0 far74_0Cuts = true := by decide +kernel

def far74_1Hard : List Nat := []

def far74_1Cuts : Marks := [([], []),
  ([], [(1785798, 1088682082, 19), (1947031, 1088715067, 9), (2023550, 1088730542, 4)])]

theorem far74_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 10 74 19 14 14 [(0, 14)] far74_1Hard far74_1Cuts 2 4 = true
  := by decide +kernel

theorem far74_1Table : hardAll false 74 0 far74_1Hard = true := by decide +kernel

theorem far74_1Codes : codes false 74 0 far74_1Cuts = true := by decide +kernel

def far74_2Hard : List Nat := []

def far74_2Cuts : Marks := [([], [(2482923, 1088821118, 8)]),
  ([], [(2655492, 1088854158, 29), (2789160, 1088879397, 21), (2953609, 1088910037, 11), (3009943, 1088920432, 8)])]

theorem far74_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 10 74 19 14 14 [(0, 14)] far74_2Hard far74_2Cuts 4 6 = true
  := by decide +kernel

theorem far74_2Table : hardAll false 74 0 far74_2Hard = true := by decide +kernel

theorem far74_2Codes : codes false 74 0 far74_2Cuts = true := by decide +kernel

def far74_3Hard : List Nat := []

def far74_3Cuts : Marks := [([], [(3336317, 1088979656, 20), (3377148, 1088986949, 17)]),
  ([], [(3750752, 1089052529, 27), (3865506, 1089072266, 20)])]

theorem far74_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 10 74 19 14 14 [(0, 14)] far74_3Hard far74_3Cuts 6 8 = true
  := by decide +kernel

theorem far74_3Table : hardAll false 74 0 far74_3Hard = true := by decide +kernel

theorem far74_3Codes : codes false 74 0 far74_3Cuts = true := by decide +kernel

def far74_4Hard : List Nat := []

def far74_4Cuts : Marks := [([], [(4437845, 1089168028, 17)]),
  ([], [(4815903, 1089228968, 26), (4940526, 1089248673, 18), (5196641, 1089288600, 2)])]

theorem far74_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 10 74 19 14 14 [(0, 14)] far74_4Hard far74_4Cuts 8 10 = true
  := by decide +kernel

theorem far74_4Table : hardAll false 74 0 far74_4Hard = true := by decide +kernel

theorem far74_4Codes : codes false 74 0 far74_4Cuts = true := by decide +kernel

def far74_5Hard : List Nat := []

def far74_5Cuts : Marks := [([], []),
  ([], [])]

theorem far74_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 10 74 19 14 14 [(0, 14)] far74_5Hard far74_5Cuts 10 12 =
  true := by decide +kernel

theorem far74_5Table : hardAll false 74 0 far74_5Hard = true := by decide +kernel

theorem far74_5Codes : codes false 74 0 far74_5Cuts = true := by decide +kernel

def far74_6Hard : List Nat := []

def far74_6Cuts : Marks := [([], [(6544901, 1089487096, 16), (6566936, 1089490189, 15), (6613206, 1089496668, 12)]),
  ([], [(6899503, 1089536324, 26), (7130652, 1089567804, 12), (7258044, 1089584952, 5), (7306146, 1089591391, 2)])]

theorem far74_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 10 74 19 14 14 [(0, 14)] far74_6Hard far74_6Cuts 12 14 =
  true := by decide +kernel

theorem far74_6Table : hardAll false 74 0 far74_6Hard = true := by decide +kernel

theorem far74_6Codes : codes false 74 0 far74_6Cuts = true := by decide +kernel

def far74_7Hard : List Nat := []

def far74_7Cuts : Marks := [([], [(7505227, 1089617833, 21), (7555594, 1089624469, 18), (7695873, 1089642844, 10)]),
  ([], [])]

theorem far74_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 10 74 19 14 14 [(0, 14)] far74_7Hard far74_7Cuts 14 16 =
  true := by decide +kernel

theorem far74_7Table : hardAll false 74 0 far74_7Hard = true := by decide +kernel

theorem far74_7Codes : codes false 74 0 far74_7Cuts = true := by decide +kernel

def far75_0Hard : List Nat := []

def far75_0Cuts : Marks := [([], [(239801, 1089790421, 17)]),
  ([], [(1045660, 1089977714, 0)])]

theorem far75_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 11 75 19 14 14 [(0, 14)] far75_0Hard far75_0Cuts 0 2 = true
  := by decide +kernel

theorem far75_0Table : hardAll false 75 0 far75_0Hard = true := by decide +kernel

theorem far75_0Codes : codes false 75 0 far75_0Cuts = true := by decide +kernel

def far75_1Hard : List Nat := [1498218]

def far75_1Cuts : Marks := [([], []),
  ([], [(1597802, 1090097019, 30), (1971329, 1090174044, 7)])]

theorem far75_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 11 75 19 14 14 [(0, 14)] far75_1Hard far75_1Cuts 2 4 = true
  := by decide +kernel

theorem far75_1Table : hardAll false 75 0 far75_1Hard = true := by decide +kernel

theorem far75_1Codes : codes false 75 0 far75_1Cuts = true := by decide +kernel

def far75_2Hard : List Nat := []

def far75_2Cuts : Marks := [([], []),
  ([], [(2686997, 1090314157, 27)])]

theorem far75_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 11 75 19 14 14 [(0, 14)] far75_2Hard far75_2Cuts 4 6 = true
  := by decide +kernel

theorem far75_2Table : hardAll false 75 0 far75_2Hard = true := by decide +kernel

theorem far75_2Codes : codes false 75 0 far75_2Cuts = true := by decide +kernel

def far75_3Hard : List Nat := [3575796]

def far75_3Cuts : Marks := [([], []),
  ([], [])]

theorem far75_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 11 75 19 14 14 [(0, 14)] far75_3Hard far75_3Cuts 6 8 = true
  := by decide +kernel

theorem far75_3Table : hardAll false 75 0 far75_3Hard = true := by decide +kernel

theorem far75_3Codes : codes false 75 0 far75_3Cuts = true := by decide +kernel

def far75_4Hard : List Nat := []

def far75_4Cuts : Marks := [([], []),
  ([], [(5164749, 1090628331, 4)])]

theorem far75_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 11 75 19 14 14 [(0, 14)] far75_4Hard far75_4Cuts 8 10 = true
  := by decide +kernel

theorem far75_4Table : hardAll false 75 0 far75_4Hard = true := by decide +kernel

theorem far75_4Codes : codes false 75 0 far75_4Cuts = true := by decide +kernel

def far75_5Hard : List Nat := []

def far75_5Cuts : Marks := [([], []),
  ([], [])]

theorem far75_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 11 75 19 14 14 [(0, 14)] far75_5Hard far75_5Cuts 10 12 =
  true := by decide +kernel

theorem far75_5Table : hardAll false 75 0 far75_5Hard = true := by decide +kernel

theorem far75_5Codes : codes false 75 0 far75_5Cuts = true := by decide +kernel

def far75_6Hard : List Nat := []

def far75_6Cuts : Marks := [([], [(6309141, 1090713341, 30)]),
  ([], [])]

theorem far75_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 11 75 19 14 14 [(0, 14)] far75_6Hard far75_6Cuts 12 14 =
  true := by decide +kernel

theorem far75_6Table : hardAll false 75 0 far75_6Hard = true := by decide +kernel

theorem far75_6Codes : codes false 75 0 far75_6Cuts = true := by decide +kernel

def far75_7Hard : List Nat := []

def far75_7Cuts : Marks := [([], []),
  ([], [(7955059, 1090824657, 26), (8152073, 1090837224, 14), (8373617, 1090851176, 0)])]

theorem far75_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 11 75 19 14 14 [(0, 14)] far75_7Hard far75_7Cuts 14 16 =
  true := by decide +kernel

theorem far75_7Table : hardAll false 75 0 far75_7Hard = true := by decide +kernel

theorem far75_7Codes : codes false 75 0 far75_7Cuts = true := by decide +kernel

def far76_0Hard : List Nat := []

def far76_0Cuts : Marks := [([], []),
  ([], [(552707, 1090919030, 30), (793989, 1090946954, 15), (892018, 1090958090, 9), (1041495, 1090974845, 0)])]

theorem far76_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 12 76 19 14 14 [(0, 14)] far76_0Hard far76_0Cuts 0 2 = true
  := by decide +kernel

theorem far76_0Table : hardAll false 76 0 far76_0Hard = true := by decide +kernel

theorem far76_0Codes : codes false 76 0 far76_0Cuts = true := by decide +kernel

def far76_1Hard : List Nat := []

def far76_1Cuts : Marks := [([], [(1261979, 1090999082, 18)]),
  ([], [])]

theorem far76_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 12 76 19 14 14 [(0, 14)] far76_1Hard far76_1Cuts 2 4 = true
  := by decide +kernel

theorem far76_1Table : hardAll false 76 0 far76_1Hard = true := by decide +kernel

theorem far76_1Codes : codes false 76 0 far76_1Cuts = true := by decide +kernel

def far76_2Hard : List Nat := []

def far76_2Cuts : Marks := [([], []),
  ([], [])]

theorem far76_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 12 76 19 14 14 [(0, 14)] far76_2Hard far76_2Cuts 4 6 = true
  := by decide +kernel

theorem far76_2Table : hardAll false 76 0 far76_2Hard = true := by decide +kernel

theorem far76_2Codes : codes false 76 0 far76_2Cuts = true := by decide +kernel

def far76_3Hard : List Nat := []

def far76_3Cuts : Marks := [([], []),
  ([], [])]

theorem far76_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 12 76 19 14 14 [(0, 14)] far76_3Hard far76_3Cuts 6 8 = true
  := by decide +kernel

theorem far76_3Table : hardAll false 76 0 far76_3Hard = true := by decide +kernel

theorem far76_3Codes : codes false 76 0 far76_3Cuts = true := by decide +kernel

def far76_4Hard : List Nat := []

def far76_4Cuts : Marks := [([], []),
  ([], [])]

theorem far76_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 12 76 19 14 14 [(0, 14)] far76_4Hard far76_4Cuts 8 10 = true
  := by decide +kernel

theorem far76_4Table : hardAll false 76 0 far76_4Hard = true := by decide +kernel

theorem far76_4Codes : codes false 76 0 far76_4Cuts = true := by decide +kernel

def far76_5Hard : List Nat := []

def far76_5Cuts : Marks := [([], [(5679668, 1091394330, 5)]),
  ([], [(5934251, 1091413136, 21)])]

theorem far76_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 12 76 19 14 14 [(0, 14)] far76_5Hard far76_5Cuts 10 12 =
  true := by decide +kernel

theorem far76_5Table : hardAll false 76 0 far76_5Hard = true := by decide +kernel

theorem far76_5Codes : codes false 76 0 far76_5Cuts = true := by decide +kernel

def far76_6Hard : List Nat := []

def far76_6Cuts : Marks := [([], [(6295236, 1091439239, 31)]),
  ([], [(6822597, 1091476239, 31), (7285752, 1091507692, 3)])]

theorem far76_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 12 76 19 14 14 [(0, 14)] far76_6Hard far76_6Cuts 12 14 =
  true := by decide +kernel

theorem far76_6Table : hardAll false 76 0 far76_6Hard = true := by decide +kernel

theorem far76_6Codes : codes false 76 0 far76_6Cuts = true := by decide +kernel

def far76_7Hard : List Nat := []

def far76_7Cuts : Marks := [([], [(7440724, 1091518009, 25)]),
  ([], [])]

theorem far76_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 12 76 19 14 14 [(0, 14)] far76_7Hard far76_7Cuts 14 16 =
  true := by decide +kernel

theorem far76_7Table : hardAll false 76 0 far76_7Hard = true := by decide +kernel

theorem far76_7Codes : codes false 76 0 far76_7Cuts = true := by decide +kernel

def far77_0Hard : List Nat := []

def far77_0Cuts : Marks := [([], [(197215, 1091603364, 19)]),
  ([], [(885132, 1091684187, 9)])]

theorem far77_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 13 77 19 14 14 [(0, 14)] far77_0Hard far77_0Cuts 0 2 = true
  := by decide +kernel

theorem far77_0Table : hardAll false 77 0 far77_0Hard = true := by decide +kernel

theorem far77_0Codes : codes false 77 0 far77_0Cuts = true := by decide +kernel

def far77_1Hard : List Nat := []

def far77_1Cuts : Marks := [([], []),
  ([], [(1933385, 1091796484, 9)])]

theorem far77_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 13 77 19 14 14 [(0, 14)] far77_1Hard far77_1Cuts 2 4 = true
  := by decide +kernel

theorem far77_1Table : hardAll false 77 0 far77_1Hard = true := by decide +kernel

theorem far77_1Codes : codes false 77 0 far77_1Cuts = true := by decide +kernel

def far77_2Hard : List Nat := []

def far77_2Cuts : Marks := [([], [(2445086, 1091847222, 10)]),
  ([], [])]

theorem far77_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 13 77 19 14 14 [(0, 14)] far77_2Hard far77_2Cuts 4 6 = true
  := by decide +kernel

theorem far77_2Table : hardAll false 77 0 far77_2Hard = true := by decide +kernel

theorem far77_2Codes : codes false 77 0 far77_2Cuts = true := by decide +kernel

def far77_3Hard : List Nat := []

def far77_3Cuts : Marks := [([], []),
  ([], [(4088409, 1091995315, 6)])]

theorem far77_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 13 77 19 14 14 [(0, 14)] far77_3Hard far77_3Cuts 6 8 = true
  := by decide +kernel

theorem far77_3Table : hardAll false 77 0 far77_3Hard = true := by decide +kernel

theorem far77_3Codes : codes false 77 0 far77_3Cuts = true := by decide +kernel

def far77_4Hard : List Nat := [4345277]

def far77_4Cuts : Marks := [([], [(4711882, 1092046447, 0)]),
  ([], [(5098492, 1092076946, 8), (5101502, 1092077180, 8)])]

theorem far77_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 13 77 19 14 14 [(0, 14)] far77_4Hard far77_4Cuts 8 10 = true
  := by decide +kernel

theorem far77_4Table : hardAll false 77 0 far77_4Hard = true := by decide +kernel

theorem far77_4Codes : codes false 77 0 far77_4Cuts = true := by decide +kernel

def far77_5Hard : List Nat := []

def far77_5Cuts : Marks := [([], []),
  ([], [])]

theorem far77_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 13 77 19 14 14 [(0, 14)] far77_5Hard far77_5Cuts 10 12 =
  true := by decide +kernel

theorem far77_5Table : hardAll false 77 0 far77_5Hard = true := by decide +kernel

theorem far77_5Codes : codes false 77 0 far77_5Cuts = true := by decide +kernel

def far77_6Hard : List Nat := []

def far77_6Cuts : Marks := [([], [(6670946, 1092192586, 8)]),
  ([], [])]

theorem far77_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 13 77 19 14 14 [(0, 14)] far77_6Hard far77_6Cuts 12 14 =
  true := by decide +kernel

theorem far77_6Table : hardAll false 77 0 far77_6Hard = true := by decide +kernel

theorem far77_6Codes : codes false 77 0 far77_6Cuts = true := by decide +kernel

def far77_7Hard : List Nat := []

def far77_7Cuts : Marks := [([], [(7852072, 1092271763, 0)]),
  ([], [])]

theorem far77_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 13 77 19 14 14 [(0, 14)] far77_7Hard far77_7Cuts 14 16 =
  true := by decide +kernel

theorem far77_7Table : hardAll false 77 0 far77_7Hard = true := by decide +kernel

theorem far77_7Codes : codes false 77 0 far77_7Cuts = true := by decide +kernel

def far78_0Hard : List Nat := []

def far78_0Cuts : Marks := [([], [(263919, 1092338327, 15)]),
  ([], [])]

theorem far78_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 14 78 19 14 14 [(0, 14)] far78_0Hard far78_0Cuts 0 2 = true
  := by decide +kernel

theorem far78_0Table : hardAll false 78 0 far78_0Hard = true := by decide +kernel

theorem far78_0Codes : codes false 78 0 far78_0Cuts = true := by decide +kernel

def far78_1Hard : List Nat := []

def far78_1Cuts : Marks := [([], [(1542875, 1092482886, 1)]),
  ([], [(2056643, 1092535776, 2)])]

theorem far78_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 14 78 19 14 14 [(0, 14)] far78_1Hard far78_1Cuts 2 4 = true
  := by decide +kernel

theorem far78_1Table : hardAll false 78 0 far78_1Hard = true := by decide +kernel

theorem far78_1Codes : codes false 78 0 far78_1Cuts = true := by decide +kernel

def far78_2Hard : List Nat := []

def far78_2Cuts : Marks := [([], []),
  ([], [])]

theorem far78_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 14 78 19 14 14 [(0, 14)] far78_2Hard far78_2Cuts 4 6 = true
  := by decide +kernel

theorem far78_2Table : hardAll false 78 0 far78_2Hard = true := by decide +kernel

theorem far78_2Codes : codes false 78 0 far78_2Cuts = true := by decide +kernel

def far78_3Hard : List Nat := []

def far78_3Cuts : Marks := [([], [(3404777, 1092663066, 16)]),
  ([], [])]

theorem far78_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 14 78 19 14 14 [(0, 14)] far78_3Hard far78_3Cuts 6 8 = true
  := by decide +kernel

theorem far78_3Table : hardAll false 78 0 far78_3Hard = true := by decide +kernel

theorem far78_3Codes : codes false 78 0 far78_3Cuts = true := by decide +kernel

def far78_4Hard : List Nat := []

def far78_4Cuts : Marks := [([], [(4606217, 1092764794, 6)]),
  ([], [(4771059, 1092778012, 28), (5230242, 1092813976, 0), (5241468, 1092814840, 0)])]

theorem far78_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 14 78 19 14 14 [(0, 14)] far78_4Hard far78_4Cuts 8 10 = true
  := by decide +kernel

theorem far78_4Table : hardAll false 78 0 far78_4Hard = true := by decide +kernel

theorem far78_4Codes : codes false 78 0 far78_4Cuts = true := by decide +kernel

def far78_5Hard : List Nat := []

def far78_5Cuts : Marks := [([], [(5517120, 1092835835, 15)]),
  ([], [])]

theorem far78_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 14 78 19 14 14 [(0, 14)] far78_5Hard far78_5Cuts 10 12 =
  true := by decide +kernel

theorem far78_5Table : hardAll false 78 0 far78_5Hard = true := by decide +kernel

theorem far78_5Codes : codes false 78 0 far78_5Cuts = true := by decide +kernel

end AsIf.Digamma
