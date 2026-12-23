import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run12. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run12_27Hard : List Nat := []

def run12_27Cuts : Marks := [([(1, .cols .cell (.cols .cell (.cols .cell .cell))), (2, .cols (.cols .cell .cell) (.cols .cell .cell))], []),
  ([(1, .cols .cell (.cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell))))], [(4384532, 1055045639, 0), (4421404, 1040390012, 0), (4431621,
  1065183378, 1)]),
  ([(1, .cols .cell (.cols .cell (.cols (.cols .cell (.rows .cell .cell)) .cell)))], [(4474644, 1055281509, 0), (4488988, 1040743110, 0)]),
  ([(1, .cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell))], [(4638494, 1031675271, 0)]),
  ([(1, .cols .cell (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols .cell .cell)))), (2, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols .cell .cell), (2, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols .cell .cell)], [(5105438, 1036463353, 0)]),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([(1, .cols .cell (.cols .cell (.cols (.cols .cell .cell) (.cols .cell .cell))))], []),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([(1, .cols .cell .cell)], [(5541644, 1062454995, 1)]),
  ([(1, .cols (.cols .cell .cell) .cell)], [(5701382, 1065772794, 1)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], []),
  ([(1, .cols .cell .cell)], []),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([], [])]

theorem run12_27Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 4 33 10 6 7 129087 0 12 6 4096 1791 1823 [(5, 0), (6, 0), (6, 1), (6,
  2), (6, 3), (6, 4)] [(4, 2)] run12_27Hard run12_27Cuts 32 48 = true := by decide +kernel

theorem run12_27Table : hardAll true 76 0 run12_27Hard = true := by decide +kernel

theorem run12_27Codes : codes true 76 0 run12_27Cuts = true := by decide +kernel

def run12_28Hard : List Nat := [4402975]

def run12_28Cuts : Marks := [([(1, .cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)) (.cols .cell .cell))], []),
  ([(1, .cols (.cols (.cols (.cols (.rows (.rows (.rows (.rows .cell .cell) .cell) (.rows (.rows .cell .cell) (.rows (.rows .gone (.rows .gone .cell))
  (.rows (.rows .cell .cell) .cell)))) (.rows (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell) (.rows (.rows .cell .cell) .cell)) (.rows .cell
  (.rows .cell .cell)))) .cell) (.cols .cell (.rows .cell .cell))) .cell) (.cols (.cols .cell .cell) .cell))], [(4376351, 3109656529, 0), (4378399,
  3091565722, 0), (4380447, 955094328, 0), (4398879, 986441216, 0), (4421407, 995707757, 0), (4433696, 3172707291, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.rows (.rows .cell .cell) (.rows .cell (.rows .cell (.rows .cell (.rows (.rows .cell .cell) .cell))))) (.rows .cell
  (.rows .cell .cell))) .cell) (.cols .cell .cell)) (.cols .cell .cell))], [(4466463, 1004515434, 0), (4493087, 1007795536, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell) .cell) .cell) (.cols (.rows .cell .cell) .cell)) (.cols (.cols
  .cell .cell) .cell)) (.cols .cell .cell))], [(4704032, 3163320322, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.rows .cell .cell) .cell) (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell .cell))], []),
  ([(1, .cols (.cols (.cols (.cols (.rows .cell .cell) (.rows (.rows .cell (.rows .cell (.rows (.rows .cell .cell) .cell))) (.rows (.rows (.rows (.rows
  (.rows .cell .cell) .cell) (.rows (.rows .cell .gone) .gone)) (.rows (.rows (.rows .gone .cell) (.rows .cell .cell)) (.rows (.rows .cell .cell)
  .cell))) (.rows (.rows .cell (.rows .cell .cell)) (.rows .cell .cell))))) (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell)) (.cols .cell
  .cell))], [(4927264, 3111758219, 0), (4929312, 3098596423, 0), (4931360, 949067223, 0), (4933408, 963248546, 0), (4935456, 969250560, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell (.rows (.rows (.rows (.rows .cell .cell) .cell) (.rows .cell .cell)) (.rows .cell .cell))) (.cols .cell .cell))
  (.cols .cell .cell)) (.cols .cell .cell))], [(5050144, 1007851085, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.rows .cell (.rows (.rows .cell .cell) .cell)) (.rows (.rows .cell (.rows (.rows .cell .cell) .cell)) .cell)) (.cols
  (.rows (.rows .cell .cell) .cell) .cell)) (.cols (.cols .cell .cell) .cell)) (.cols .cell (.cols (.cols .cell .cell) .cell)))], [(5224224,
  1018345549, 0), (5234464, 1018749217, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.rows (.rows .cell .cell) .cell) (.rows .cell .cell)) (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell)) (.cols
  (.cols .cell .cell) .cell))], []),
  ([(1, .cols (.cols (.cols (.cols .cell (.rows .cell .cell)) (.cols (.rows (.rows (.rows .cell (.rows .cell .cell)) .cell) (.rows (.rows .cell .cell)
  (.rows (.rows .cell .cell) (.rows .cell (.rows .cell .cell))))) .cell)) (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell))], [(5406498,
  3176072222, 0), (5476129, 3139659675, 0), (5504801, 3118479435, 0)]),
  ([(1, .cols (.cols (.cols .cell (.cols (.rows (.rows (.rows (.rows (.rows (.rows .cell .gone) .gone) (.rows (.rows .cell .cell) (.rows .cell .cell)))
  (.rows (.rows .cell .cell) .cell)) (.rows .cell .cell)) (.rows (.rows (.rows .cell .cell) .cell) (.rows .cell (.rows (.rows .cell .cell) .cell))))
  .cell)) (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell))], [(5508897, 3104530177, 0), (5510945, 930222276, 0), (5512993,
  959028037, 0), (5515041, 966920150, 0), (5521185, 977588859, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) (.cols (.rows (.rows .cell .cell) (.rows (.rows .cell .cell) .cell)) .cell)) (.cols .cell .cell)) (.cols
  .cell .cell))], [(5732128, 1030710323, 0)])]

theorem run12_28Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 2 33 10 6 7 129087 0 12 6 4096 1823 1839 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (5, 0), (6, 0), (6, 1), (6, 2)] [(4, 1)] run12_28Hard run12_28Cuts 32 44 = true := by decide +kernel

theorem run12_28Table : hardAll true 76 0 run12_28Hard = true := by decide +kernel

theorem run12_28Codes : codes true 76 0 run12_28Cuts = true := by decide +kernel

def run12_29Hard : List Nat := []

def run12_29Cuts : Marks := [([(1, .cols (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell))], [(5779232, 1031604216, 0), (5877537,
  1020615818, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell (.rows .cell .cell)) (.cols (.rows .cell (.rows (.rows (.rows .cell .cell) .cell) .cell)) (.rows .cell (.rows
  .cell (.rows .cell (.rows .cell .cell)))))) (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell .cell) .cell))], [(6000418, 3154739013, 0)]),
  ([(1, .cols (.cols (.cols .cell (.cols .cell (.rows (.rows .cell (.rows .cell (.rows .cell (.rows .cell (.rows .cell .cell))))) (.rows (.rows .cell
  (.rows (.rows (.rows .cell .cell) (.rows .cell .gone)) (.rows .gone (.rows .cell .cell)))) (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell)
  (.rows .cell .cell)))))) (.cols (.cols .cell .cell) .cell)) (.cols .cell (.cols .cell (.cols .cell .cell))))], [(6043426, 3148952738, 0), (6053664,
  1034276264, 0), (6119202, 3107178343, 0), (6121250, 3086890943, 0), (6123298, 954755133, 0), (6125346, 964957422, 0), (6127394, 969805089, 0),
  (6135586, 981133725, 0)]),
  ([(1, .cols (.cols (.cols .cell (.cols .cell (.rows (.rows (.rows .cell .cell) .cell) (.rows (.rows .cell (.rows .cell .cell)) .cell)))) (.cols (.cols
  .cell .cell) .cell)) (.cols .cell .cell))], [])]

theorem run12_29Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 2 33 10 6 7 129087 0 12 6 4096 1823 1839 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (5, 0), (6, 0), (6, 1), (6, 2)] [(4, 1)] run12_29Hard run12_29Cuts 44 48 = true := by decide +kernel

theorem run12_29Table : hardAll true 76 0 run12_29Hard = true := by decide +kernel

theorem run12_29Codes : codes true 76 0 run12_29Cuts = true := by decide +kernel

def run12_30Hard : List Nat := [4626245]

def run12_30Cuts : Marks := [([(14, .cols .cell (.cols .cell .cell)), (15, .cols .cell .cell), (17, .cols .cell .cell)], []),
  ([(15, .cols .cell .cell), (17, .cols .cell .cell)], [(4401011, 3232881459, 12)]),
  ([(17, .cols .cell .cell)], []),
  ([(16, .cols .cell .cell), (17, .cols .cell .cell)], []),
  ([(17, .cols .cell .cell)], []),
  ([(15, .cols .cell .cell), (17, .cols .cell .cell)], []),
  ([(17, .cols .cell .cell)], []),
  ([(10, .cols (.cols (.cols .cell .cell) .cell) .cell), (15, .cols (.cols .cell .cell) .cell), (17, .cols .cell .cell)], []),
  ([(15, .cols .cell .cell), (16, .cols .cell .cell), (17, .cols (.cols .cell .cell) .cell)], []),
  ([(14, .cols .cell (.cols .cell .cell)), (15, .cols .cell .cell), (17, .cols .cell .cell)], [(5433141, 3211884553, 16)]),
  ([(15, .cols .cell .cell), (17, .cols .cell .cell)], []),
  ([(17, .cols .cell .cell)], []),
  ([(17, .cols .cell .cell)], [(5850953, 3221429926, 15)]),
  ([(17, .cols .cell .cell)], []),
  ([(5, .cols .cell .cell), (9, .cols .cell .cell), (10, .cols (.cols (.cols .cell .cell) .cell) .cell), (17, .cols .cell .cell)], []),
  ([(15, .cols (.cols .cell .cell) .cell), (17, .cols (.cols .cell .cell) .cell)], [(6188912, 3231962271, 12)])]

theorem run12_30Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 4 33 10 6 7 129087 0 12 6 4096 1839 1991 [(6, 0), (6, 1), (6, 2), (6,
  3), (6, 4)] [(4, 4), (3, 9), (2, 4)] run12_30Hard run12_30Cuts 32 48 = true := by decide +kernel

theorem run12_30Table : hardAll true 76 0 run12_30Hard = true := by decide +kernel

theorem run12_30Codes : codes true 76 0 run12_30Cuts = true := by decide +kernel

def run12_31Hard : List Nat := []

def run12_31Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([(25, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run12_31Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 2 33 10 6 7 129087 0 12 6 4096 1991 2043 [(6, 0), (6, 1), (6, 2)] [(2,
  5), (1, 10), (0, 12)] run12_31Hard run12_31Cuts 32 48 = true := by decide +kernel

theorem run12_31Table : hardAll true 76 0 run12_31Hard = true := by decide +kernel

theorem run12_31Codes : codes true 76 0 run12_31Cuts = true := by decide +kernel

def run12_32Hard : List Nat := []

def run12_32Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run12_32Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 0 33 10 6 7 129087 0 12 6 4096 2043 2048 [(6, 0)] [(0, 5)]
  run12_32Hard run12_32Cuts 32 48 = true := by decide +kernel

theorem run12_32Table : hardAll true 76 0 run12_32Hard = true := by decide +kernel

theorem run12_32Codes : codes true 76 0 run12_32Cuts = true := by decide +kernel

def run12_33Hard : List Nat := []

def run12_33Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(1, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run12_33Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 2 33 10 6 7 129087 0 12 6 4096 1 43 [(6, 0), (6, 1), (6, 2)] [(0, 16),
  (1, 9), (2, 2)] run12_33Hard run12_33Cuts 48 64 = true := by decide +kernel

theorem run12_33Table : hardAll true 76 0 run12_33Hard = true := by decide +kernel

theorem run12_33Codes : codes true 76 0 run12_33Cuts = true := by decide +kernel

def run12_34Hard : List Nat := []

def run12_34Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7067712, 1109609966, 16)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(11, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run12_34Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 4 33 10 6 7 129087 0 12 6 4096 43 239 [(6, 2), (6, 3), (6, 4)] [(2,
  7), (3, 9), (4, 6)] run12_34Hard run12_34Cuts 48 64 = true := by decide +kernel

theorem run12_34Table : hardAll true 76 0 run12_34Hard = true := by decide +kernel

theorem run12_34Codes : codes true 76 0 run12_34Cuts = true := by decide +kernel

def run12_35Hard : List Nat := [6343272, 8319608]

def run12_35Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7789038, 1095022296, 4)]),
  ([], [(7975165, 1099259094, 13)]),
  ([], [(8088235, 1093459842, 0)]),
  ([], []),
  ([], [])]

theorem run12_35Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 6 33 10 6 7 129087 0 12 6 4096 239 703 [(6, 4), (6, 5), (6, 6)] [(4,
  3), (5, 9), (6, 2)] run12_35Hard run12_35Cuts 48 64 = true := by decide +kernel

theorem run12_35Table : hardAll true 76 0 run12_35Hard = true := by decide +kernel

theorem run12_35Codes : codes true 76 0 run12_35Cuts = true := by decide +kernel

def run12_36Hard : List Nat := []

def run12_36Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([(3, .cols .cell .cell)], []),
  ([], [(6915157, 1091050766, 3)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7424973, 1091775344, 5)]),
  ([], [(7513246, 1090708516, 2)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(2, .cols .cell (.cols .cell .cell))], []),
  ([], [])]

theorem run12_36Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 6 33 10 6 7 129087 0 12 6 4096 703 1343 [(6, 4), (6, 5), (6, 6)] [(6,
  10)] run12_36Hard run12_36Cuts 48 64 = true := by decide +kernel

theorem run12_36Table : hardAll true 76 0 run12_36Hard = true := by decide +kernel

theorem run12_36Codes : codes true 76 0 run12_36Cuts = true := by decide +kernel

def run12_37Hard : List Nat := []

def run12_37Cuts : Marks := [([], []),
  ([], [(6546872, 1087122367, 12)]),
  ([], [(6612633, 1081220499, 5)]),
  ([(1, .cols .cell .cell)], [(6803187, 1071522484, 1)]),
  ([], []),
  ([(1, .cols .cell (.cols (.cols .cell .cell) .cell))], [(6985485, 1063502244, 0)]),
  ([(3, .cols .cell (.cols .cell .cell))], []),
  ([], [(7282297, 1082861510, 6)]),
  ([], []),
  ([], []),
  ([(1, .cols .cell .cell)], []),
  ([], [(7782052, 1080700315, 4)]),
  ([], [(7909086, 1075386091, 3)]),
  ([], [(8079098, 1070395071, 1)]),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([], [(8326848, 1078480465, 3), (8349007, 1088915309, 13)])]

theorem run12_37Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 6 33 10 6 7 129087 0 12 6 4096 1343 1807 [(6, 1), (6, 2), (6, 3), (6,
  4), (6, 5), (6, 6)] [(6, 2), (5, 9), (4, 3)] run12_37Hard run12_37Cuts 48 64 = true := by decide +kernel

theorem run12_37Table : hardAll true 76 0 run12_37Hard = true := by decide +kernel

theorem run12_37Codes : codes true 76 0 run12_37Cuts = true := by decide +kernel

def run12_38Hard : List Nat := []

def run12_38Cuts : Marks := [([(1, .cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell))], []),
  ([], []),
  ([], [(6663960, 1055313312, 0), (6680347, 1051303581, 0)]),
  ([], []),
  ([(1, .cols .cell .cell)], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], [(6985493, 1058467173, 0)]),
  ([(1, .cols .cell .cell)], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols .cell (.rows (.rows .cell .cell) .cell)))))], []),
  ([(1, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols .cell (.cols (.cols .cell .cell) .cell))], [(8021782, 1058908986, 0)]),
  ([], []),
  ([(1, .cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell (.cols .cell .cell)) .cell))], [])]

theorem run12_38Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 4 33 10 6 7 129087 0 12 6 4096 1807 1823 [(4, 0), (5, 0), (6, 0), (6,
  1), (6, 2), (6, 3), (6, 4)] [(4, 1)] run12_38Hard run12_38Cuts 48 64 = true := by decide +kernel

theorem run12_38Table : hardAll true 76 0 run12_38Hard = true := by decide +kernel

theorem run12_38Codes : codes true 76 0 run12_38Cuts = true := by decide +kernel

def run12_39Hard : List Nat := [6766371, 7909165]

def run12_39Cuts : Marks := [([(1, .cols (.cols (.cols .cell (.cols .cell (.rows (.rows .cell (.rows .cell (.rows .cell (.rows .cell .cell)))) .cell))) (.cols (.cols .cell .cell)
  .cell)) (.cols .cell .cell))], [(6397738, 3199051617, 0), (6414115, 3166698766, 0)]),
  ([(1, .cols (.cols (.cols .cell (.cols (.rows (.rows .cell .cell) .cell) (.rows .cell .cell))) (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell
  .cell) (.cols .cell .cell)))], [(6442786, 1018382935, 0)]),
  ([(1, .cols (.cols (.cols .cell (.cols .cell (.rows .cell (.rows .cell .cell)))) (.cols (.cols (.rows (.rows (.rows .cell .cell) .cell) (.rows .cell
  (.rows (.rows .cell .cell) .cell))) .cell) .cell)) (.cols (.cols .cell .cell) .cell))], [(6584100, 3177479983, 0), (6625059, 3155700159, 0)]),
  ([(1, .cols (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols (.rows .cell (.rows (.rows (.rows .cell (.rows (.rows .cell .gone) .gone)) (.rows
  (.rows (.rows .gone .cell) .cell) (.rows .cell .cell))) (.rows (.rows (.rows .cell .cell) .cell) (.rows .cell .cell)))) .cell) .cell)) (.cols (.cols
  .cell .cell) (.cols .cell .cell)))], [(6741795, 3133812836, 0), (6743843, 3132650288, 0), (6762275, 3108454458, 0), (6764323, 3093700336, 0),
  (6768419, 962714252, 0)]),
  ([(1, .cols (.cols .cell (.cols (.cols (.rows (.rows .cell .cell) (.rows .cell .cell)) .cell) (.cols .cell .cell))) (.cols (.cols .cell .cell)
  .cell))], [(6825763, 998427049, 0), (6829859, 999005077, 0), (6876963, 1005641228, 0)]),
  ([(1, .cols (.cols (.cols .cell .cell) (.cols (.cols (.rows .cell .cell) .cell) (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell))], []),
  ([(1, .cols (.cols (.cols .cell .cell) (.cols (.cols (.rows .cell .cell) (.rows .cell .cell)) (.cols (.rows .cell .cell) .cell))) (.cols (.cols .cell
  .cell) .cell))], [(7092001, 1037870583, 0), (7200548, 3162308280, 0)]),
  ([(1, .cols (.cols .cell (.cols (.cols .cell (.rows .cell (.rows .cell (.rows (.rows .cell .cell) .cell)))) (.cols .cell .cell))) (.cols (.cols .cell
  .cell) .cell))], [(7214886, 3184746896, 0), (7276324, 3157102005, 0)]),
  ([(1, .cols (.cols .cell (.cols (.cols .cell (.rows (.rows .cell (.rows (.rows .cell (.rows .cell .cell)) (.rows .cell .cell))) (.rows (.rows .cell
  (.rows (.rows .cell (.rows .cell .cell)) (.rows .cell (.rows .cell .cell)))) (.rows (.rows .gone (.rows (.rows .cell .cell) (.rows .cell .cell)))
  (.rows (.rows .cell (.rows .cell .cell)) .cell))))) (.cols .cell .cell))) (.cols (.cols .cell (.cols .cell .cell)) .cell))], [(7384868, 3144791080,
  0), (7421732, 3132192057, 0), (7434020, 3122086965, 0), (7440164, 3108372755, 0), (7442212, 3094964371, 0), (7444260, 949129368, 0), (7446308,
  961603135, 0), (7448356, 967589850, 0)]),
  ([(1, .cols (.cols .cell (.cols (.cols .cell (.rows (.rows (.rows (.rows .cell .cell) .cell) (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell)
  .cell)) (.rows .cell .cell))) (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell))], [(7472932, 989219439, 0), (7477029, 3173783113, 0),
  (7550756, 1004401072, 0)]),
  ([(1, .cols (.cols (.cols .cell .cell) (.cols (.cols .cell (.rows (.rows .cell .cell) .cell)) (.cols .cell .cell))) (.cols (.cols .cell .cell)
  .cell))], []),
  ([(1, .cols (.cols .cell (.cols (.cols .cell (.rows (.rows .cell .cell) .cell)) (.cols .cell .cell))) (.cols (.cols (.cols .cell .cell) .cell)
  .cell))], [(7753508, 1017054899, 0), (7802660, 1018687059, 0), (7835429, 3164680365, 0)]),
  ([(1, .cols (.cols .cell (.cols (.cols (.rows .cell .cell) (.rows .cell (.rows .cell (.rows .cell .cell)))) (.cols .cell .cell))) (.cols (.cols .cell
  .cell) .cell))], [(7933735, 3184733238, 0), (7956261, 3158888726, 0)]),
  ([(1, .cols (.cols .cell (.cols (.cols .cell .cell) (.cols (.rows (.rows .cell .cell) (.rows (.rows .cell (.rows .cell (.rows .cell .cell))) .cell))
  .cell))) (.cols (.cols .cell .cell) .cell))], [(8042277, 3152389900, 0), (8085285, 3146776533, 0), (8124197, 3137692772, 0)])]

theorem run12_39Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 2 33 10 6 7 129087 0 12 6 4096 1823 1839 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (5, 0), (6, 0), (6, 1), (6, 2)] [(4, 1)] run12_39Hard run12_39Cuts 48 62 = true := by decide +kernel

theorem run12_39Table : hardAll true 76 0 run12_39Hard = true := by decide +kernel

theorem run12_39Codes : codes true 76 0 run12_39Cuts = true := by decide +kernel

def run12_40Hard : List Nat := []

def run12_40Cuts : Marks := [([(1, .cols (.cols .cell (.cols .cell (.cols (.rows (.rows (.rows (.rows .cell (.rows .cell (.rows .cell .cell))) (.rows (.rows .cell (.rows .cell
  .cell)) (.rows (.rows .cell .gone) .gone))) (.rows (.rows (.rows (.rows .gone .cell) .cell) (.rows .cell .cell)) (.rows (.rows .cell .cell) (.rows
  .cell (.rows .cell .cell))))) (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell) (.rows (.rows (.rows .cell .cell) .cell) .cell))) .cell)))
  (.cols (.cols (.cols .cell .cell) .cell) .cell))], [(8150821, 3118369863, 0), (8154917, 3107550896, 0), (8156965, 3093213107, 0), (8159013,
  949237107, 0), (8161061, 961273155, 0), (8163109, 967232984, 0), (8171301, 978656021, 0), (8212261, 995568248, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell (.cols (.rows (.rows (.rows .cell (.rows .cell (.rows .cell (.rows .cell .cell)))) (.rows (.rows .cell .cell)
  .cell)) .cell) .cell))) (.cols (.cols (.cols .cell .cell) .cell) .cell))], [(8384293, 1012838698, 0)])]

theorem run12_40Sweep : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 2 33 10 6 7 129087 0 12 6 4096 1823 1839 [(0, 0), (1, 0), (2, 0), (3,
  0), (5, 0), (6, 0), (6, 1), (6, 2)] [(4, 1)] run12_40Hard run12_40Cuts 62 64 = true := by decide +kernel

theorem run12_40Table : hardAll true 76 0 run12_40Hard = true := by decide +kernel

theorem run12_40Codes : codes true 76 0 run12_40Cuts = true := by decide +kernel

end AsIf.Digamma
