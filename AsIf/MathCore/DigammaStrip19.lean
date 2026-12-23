import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades far94, far95, far96, far97, far98, far99, far100, far101, far102. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def far94_5Hard : List Nat := []

def far94_5Cuts : Marks := [([], []),
  ([], [(6074595, 1101706899, 13)])]

theorem far94_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 30 94 19 14 14 [(0, 14)] far94_5Hard far94_5Cuts 10 12 =
  true := by decide +kernel

theorem far94_5Table : hardAll false 94 0 far94_5Hard = true := by decide +kernel

theorem far94_5Codes : codes false 94 0 far94_5Cuts = true := by decide +kernel

def far94_6Hard : List Nat := []

def far94_6Cuts : Marks := [([], [(6765461, 1101731364, 3)]),
  ([], [(6944882, 1101737534, 24)])]

theorem far94_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 30 94 19 14 14 [(0, 14)] far94_6Hard far94_6Cuts 12 14 =
  true := by decide +kernel

theorem far94_6Table : hardAll false 94 0 far94_6Hard = true := by decide +kernel

theorem far94_6Codes : codes false 94 0 far94_6Cuts = true := by decide +kernel

def far94_7Hard : List Nat := [8069232]

def far94_7Cuts : Marks := [([], [(7412711, 1101753292, 27)]),
  ([], [(7954991, 1101770983, 26)])]

theorem far94_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 30 94 19 14 14 [(0, 14)] far94_7Hard far94_7Cuts 14 16 =
  true := by decide +kernel

theorem far94_7Table : hardAll false 94 0 far94_7Hard = true := by decide +kernel

theorem far94_7Codes : codes false 94 0 far94_7Cuts = true := by decide +kernel

def far95_0Hard : List Nat := []

def far95_0Cuts : Marks := [([], [(80258, 1101789704, 27), (247242, 1101799940, 16), (304190, 1101803387, 13)]),
  ([], [(872773, 1101836604, 10)])]

theorem far95_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 31 95 19 14 14 [(0, 14)] far95_0Hard far95_0Cuts 0 2 = true
  := by decide +kernel

theorem far95_0Table : hardAll false 95 0 far95_0Hard = true := by decide +kernel

theorem far95_0Codes : codes false 95 0 far95_0Cuts = true := by decide +kernel

def far95_1Hard : List Nat := []

def far95_1Cuts : Marks := [([], []),
  ([], [(1616703, 1101877112, 29)])]

theorem far95_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 31 95 19 14 14 [(0, 14)] far95_1Hard far95_1Cuts 2 4 = true
  := by decide +kernel

theorem far95_1Table : hardAll false 95 0 far95_1Hard = true := by decide +kernel

theorem far95_1Codes : codes false 95 0 far95_1Cuts = true := by decide +kernel

def far95_2Hard : List Nat := []

def far95_2Cuts : Marks := [([], [(2317103, 1101912586, 18)]),
  ([], [(2652368, 1101928753, 30), (2722760, 1101932086, 25)])]

theorem far95_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 31 95 19 14 14 [(0, 14)] far95_2Hard far95_2Cuts 4 6 = true
  := by decide +kernel

theorem far95_2Table : hardAll false 95 0 far95_2Hard = true := by decide +kernel

theorem far95_2Codes : codes false 95 0 far95_2Cuts = true := by decide +kernel

def far95_3Hard : List Nat := []

def far95_3Cuts : Marks := [([], [(3644313, 1101973859, 1)]),
  ([], [(3758551, 1101978814, 26), (4015746, 1101989799, 10), (4062419, 1101991768, 8)])]

theorem far95_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 31 95 19 14 14 [(0, 14)] far95_3Hard far95_3Cuts 6 8 = true
  := by decide +kernel

theorem far95_3Table : hardAll false 95 0 far95_3Hard = true := by decide +kernel

theorem far95_3Codes : codes false 95 0 far95_3Cuts = true := by decide +kernel

def far95_4Hard : List Nat := []

def far95_4Cuts : Marks := [([], [(4610126, 1102014337, 6), (4690904, 1102017586, 1)]),
  ([(15, .cols .cell .cell)], [(4796103, 1102021785, 27), (5164595, 1102036237, 4)])]

theorem far95_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 31 95 19 14 14 [(0, 13), (0, 14)] far95_4Hard far95_4Cuts 8
  10 = true := by decide +kernel

theorem far95_4Table : hardAll false 95 0 far95_4Hard = true := by decide +kernel

theorem far95_4Codes : codes false 95 0 far95_4Cuts = true := by decide +kernel

def far95_5Hard : List Nat := []

def far95_5Cuts : Marks := [([], []),
  ([], [])]

theorem far95_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 31 95 19 14 14 [(0, 14)] far95_5Hard far95_5Cuts 10 12 =
  true := by decide +kernel

theorem far95_5Table : hardAll false 95 0 far95_5Hard = true := by decide +kernel

theorem far95_5Codes : codes false 95 0 far95_5Cuts = true := by decide +kernel

def far95_6Hard : List Nat := []

def far95_6Cuts : Marks := [([], [(6511558, 1102085914, 18)]),
  ([], [(6977563, 1102102060, 22), (7091850, 1102105945, 15)])]

theorem far95_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 31 95 19 14 14 [(0, 14)] far95_6Hard far95_6Cuts 12 14 =
  true := by decide +kernel

theorem far95_6Table : hardAll false 95 0 far95_6Hard = true := by decide +kernel

theorem far95_6Codes : codes false 95 0 far95_6Cuts = true := by decide +kernel

def far95_7Hard : List Nat := []

def far95_7Cuts : Marks := [([], []),
  ([], [])]

theorem far95_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 31 95 19 14 14 [(0, 14)] far95_7Hard far95_7Cuts 14 16 =
  true := by decide +kernel

theorem far95_7Table : hardAll false 95 0 far95_7Hard = true := by decide +kernel

theorem far95_7Codes : codes false 95 0 far95_7Cuts = true := by decide +kernel

def far96_0Hard : List Nat := []

def far96_0Cuts : Marks := [([], [(246752, 1102163320, 16)]),
  ([], [])]

theorem far96_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 32 96 19 14 14 [(0, 14)] far96_0Hard far96_0Cuts 0 2 = true
  := by decide +kernel

theorem far96_0Table : hardAll false 96 0 far96_0Hard = true := by decide +kernel

theorem far96_0Codes : codes false 96 0 far96_0Cuts = true := by decide +kernel

def far96_1Hard : List Nat := []

def far96_1Cuts : Marks := [([], []),
  ([], [(1890222, 1102254661, 12)])]

theorem far96_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 32 96 19 14 14 [(0, 14)] far96_1Hard far96_1Cuts 2 4 = true
  := by decide +kernel

theorem far96_1Table : hardAll false 96 0 far96_1Hard = true := by decide +kernel

theorem far96_1Codes : codes false 96 0 far96_1Cuts = true := by decide +kernel

def far96_2Hard : List Nat := []

def far96_2Cuts : Marks := [([], [(2435146, 1102281744, 11)]),
  ([], [(2718930, 1102295313, 26), (2769680, 1102297704, 22), (2964199, 1102306764, 11)])]

theorem far96_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 32 96 19 14 14 [(0, 14)] far96_2Hard far96_2Cuts 4 6 = true
  := by decide +kernel

theorem far96_2Table : hardAll false 96 0 far96_2Hard = true := by decide +kernel

theorem far96_2Codes : codes false 96 0 far96_2Cuts = true := by decide +kernel

def far96_3Hard : List Nat := []

def far96_3Cuts : Marks := [([], [(3541322, 1102332762, 7)]),
  ([], [])]

theorem far96_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 32 96 19 14 14 [(0, 14)] far96_3Hard far96_3Cuts 6 8 = true
  := by decide +kernel

theorem far96_3Table : hardAll false 96 0 far96_3Hard = true := by decide +kernel

theorem far96_3Codes : codes false 96 0 far96_3Cuts = true := by decide +kernel

def far96_4Hard : List Nat := []

def far96_4Cuts : Marks := [([], [(4524926, 1102374298, 11), (4584076, 1102376695, 8), (4637160, 1102378836, 4), (4687468, 1102380857, 1)]),
  ([], [(4742628, 1102383064, 30), (5061233, 1102395633, 11)])]

theorem far96_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 32 96 19 14 14 [(0, 14)] far96_4Hard far96_4Cuts 8 10 = true
  := by decide +kernel

theorem far96_4Table : hardAll false 96 0 far96_4Hard = true := by decide +kernel

theorem far96_4Codes : codes false 96 0 far96_4Cuts = true := by decide +kernel

def far96_5Hard : List Nat := []

def far96_5Cuts : Marks := [([], []),
  ([], [(5961672, 1102429608, 20)])]

theorem far96_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 32 96 19 14 14 [(0, 14)] far96_5Hard far96_5Cuts 10 12 =
  true := by decide +kernel

theorem far96_5Table : hardAll false 96 0 far96_5Hard = true := by decide +kernel

theorem far96_5Codes : codes false 96 0 far96_5Cuts = true := by decide +kernel

def far96_6Hard : List Nat := []

def far96_6Cuts : Marks := [([], []),
  ([], [(7161816, 1102471718, 10)])]

theorem far96_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 32 96 19 14 14 [(0, 14)] far96_6Hard far96_6Cuts 12 14 =
  true := by decide +kernel

theorem far96_6Table : hardAll false 96 0 far96_6Hard = true := by decide +kernel

theorem far96_6Codes : codes false 96 0 far96_6Cuts = true := by decide +kernel

def far96_7Hard : List Nat := []

def far96_7Cuts : Marks := [([], [(7364067, 1102478493, 30), (7393991, 1102479488, 28), (7678499, 1102488855, 11)]),
  ([], [])]

theorem far96_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 32 96 19 14 14 [(0, 14)] far96_7Hard far96_7Cuts 14 16 =
  true := by decide +kernel

theorem far96_7Table : hardAll false 96 0 far96_7Hard = true := by decide +kernel

theorem far96_7Codes : codes false 96 0 far96_7Cuts = true := by decide +kernel

def far97_0Hard : List Nat := []

def far97_0Cuts : Marks := [([], [(155598, 1102521165, 22)]),
  ([], [])]

theorem far97_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 33 97 19 14 14 [(0, 14)] far97_0Hard far97_0Cuts 0 2 = true
  := by decide +kernel

theorem far97_0Table : hardAll false 97 0 far97_0Hard = true := by decide +kernel

theorem far97_0Codes : codes false 97 0 far97_0Cuts = true := by decide +kernel

def far97_1Hard : List Nat := []

def far97_1Cuts : Marks := [([], [(1054852, 1102573629, 31), (1138326, 1102578244, 26)]),
  ([], [])]

theorem far97_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 33 97 19 14 14 [(0, 14)] far97_1Hard far97_1Cuts 2 4 = true
  := by decide +kernel

theorem far97_1Table : hardAll false 97 0 far97_1Hard = true := by decide +kernel

theorem far97_1Codes : codes false 97 0 far97_1Cuts = true := by decide +kernel

def far97_2Hard : List Nat := []

def far97_2Cuts : Marks := [([], [(2375529, 1102642257, 15)]),
  ([], [])]

theorem far97_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 33 97 19 14 14 [(0, 14)] far97_2Hard far97_2Cuts 4 6 = true
  := by decide +kernel

theorem far97_2Table : hardAll false 97 0 far97_2Hard = true := by decide +kernel

theorem far97_2Codes : codes false 97 0 far97_2Cuts = true := by decide +kernel

def far97_3Hard : List Nat := []

def far97_3Cuts : Marks := [([], [(3147319, 1102678562, 31), (3336786, 1102687104, 20), (3621991, 1102699704, 2)]),
  ([], [(3831135, 1102708754, 22)])]

theorem far97_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 33 97 19 14 14 [(0, 14)] far97_3Hard far97_3Cuts 6 8 = true
  := by decide +kernel

theorem far97_3Table : hardAll false 97 0 far97_3Hard = true := by decide +kernel

theorem far97_3Codes : codes false 97 0 far97_3Cuts = true := by decide +kernel

def far97_4Hard : List Nat := []

def far97_4Cuts : Marks := [([], []),
  ([], [(5039887, 1102758208, 12), (5125810, 1102761553, 7)])]

theorem far97_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 33 97 19 14 14 [(0, 14)] far97_4Hard far97_4Cuts 8 10 = true
  := by decide +kernel

theorem far97_4Table : hardAll false 97 0 far97_4Hard = true := by decide +kernel

theorem far97_4Codes : codes false 97 0 far97_4Cuts = true := by decide +kernel

def far97_5Hard : List Nat := []

def far97_5Cuts : Marks := [([], [(5456828, 1102774239, 18), (5604972, 1102779819, 9)]),
  ([], [])]

theorem far97_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 33 97 19 14 14 [(0, 14)] far97_5Hard far97_5Cuts 10 12 =
  true := by decide +kernel

theorem far97_5Table : hardAll false 97 0 far97_5Hard = true := by decide +kernel

theorem far97_5Codes : codes false 97 0 far97_5Cuts = true := by decide +kernel

def far97_6Hard : List Nat := []

def far97_6Cuts : Marks := [([], []),
  ([], [(6882357, 1102825618, 27), (7272402, 1102838841, 4)])]

theorem far97_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 33 97 19 14 14 [(0, 14)] far97_6Hard far97_6Cuts 12 14 =
  true := by decide +kernel

theorem far97_6Table : hardAll false 97 0 far97_6Hard = true := by decide +kernel

theorem far97_6Codes : codes false 97 0 far97_6Cuts = true := by decide +kernel

def far97_7Hard : List Nat := []

def far97_7Cuts : Marks := [([], [(7615928, 1102850218, 15), (7778075, 1102855502, 5)]),
  ([], [])]

theorem far97_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 33 97 19 14 14 [(0, 14)] far97_7Hard far97_7Cuts 14 16 =
  true := by decide +kernel

theorem far97_7Table : hardAll false 97 0 far97_7Hard = true := by decide +kernel

theorem far97_7Codes : codes false 97 0 far97_7Cuts = true := by decide +kernel

def far98_0Hard : List Nat := []

def far98_0Cuts : Marks := [([], [(250813, 1102890383, 16), (514506, 1102906147, 0)]),
  ([], [])]

theorem far98_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 34 98 19 14 14 [(0, 14)] far98_0Hard far98_0Cuts 0 2 = true
  := by decide +kernel

theorem far98_0Table : hardAll false 98 0 far98_0Hard = true := by decide +kernel

theorem far98_0Codes : codes false 98 0 far98_0Cuts = true := by decide +kernel

def far98_1Hard : List Nat := []

def far98_1Cuts : Marks := [([], [(1105262, 1102939829, 28), (1278599, 1102949315, 17)]),
  ([], [(1743968, 1102973966, 21)])]

theorem far98_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 34 98 19 14 14 [(0, 14)] far98_1Hard far98_1Cuts 2 4 = true
  := by decide +kernel

theorem far98_1Table : hardAll false 98 0 far98_1Hard = true := by decide +kernel

theorem far98_1Codes : codes false 98 0 far98_1Cuts = true := by decide +kernel

def far98_2Hard : List Nat := []

def far98_2Cuts : Marks := [([], [(2291441, 1103001555, 20), (2337762, 1103003823, 17)]),
  ([], [])]

theorem far98_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 34 98 19 14 14 [(0, 14)] far98_2Hard far98_2Cuts 4 6 = true
  := by decide +kernel

theorem far98_2Table : hardAll false 98 0 far98_2Hard = true := by decide +kernel

theorem far98_2Codes : codes false 98 0 far98_2Cuts = true := by decide +kernel

def far98_3Hard : List Nat := []

def far98_3Cuts : Marks := [([], [(3569400, 1103060811, 6)]),
  ([], [(3739446, 1103068214, 27), (4149780, 1103085660, 2)])]

theorem far98_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 34 98 19 14 14 [(0, 14)] far98_3Hard far98_3Cuts 6 8 = true
  := by decide +kernel

theorem far98_3Table : hardAll false 98 0 far98_3Hard = true := by decide +kernel

theorem far98_3Codes : codes false 98 0 far98_3Cuts = true := by decide +kernel

def far98_4Hard : List Nat := []

def far98_4Cuts : Marks := [([], [(4248867, 1103089787, 28)]),
  ([], [(5213327, 1103128345, 1)])]

theorem far98_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 34 98 19 14 14 [(0, 14)] far98_4Hard far98_4Cuts 8 10 = true
  := by decide +kernel

theorem far98_4Table : hardAll false 98 0 far98_4Hard = true := by decide +kernel

theorem far98_4Codes : codes false 98 0 far98_4Cuts = true := by decide +kernel

def far98_5Hard : List Nat := []

def far98_5Cuts : Marks := [([], []),
  ([], [(6078099, 1103160662, 13), (6097206, 1103161354, 11)])]

theorem far98_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 34 98 19 14 14 [(0, 14)] far98_5Hard far98_5Cuts 10 12 =
  true := by decide +kernel

theorem far98_5Table : hardAll false 98 0 far98_5Hard = true := by decide +kernel

theorem far98_5Codes : codes false 98 0 far98_5Cuts = true := by decide +kernel

def far98_6Hard : List Nat := []

def far98_6Cuts : Marks := [([], [(6315477, 1103169195, 30), (6467452, 1103174586, 21)]),
  ([], [(7057777, 1103195016, 17), (7329867, 1103204171, 0)])]

theorem far98_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 34 98 19 14 14 [(0, 14)] far98_6Hard far98_6Cuts 12 14 =
  true := by decide +kernel

theorem far98_6Table : hardAll false 98 0 far98_6Hard = true := by decide +kernel

theorem far98_6Codes : codes false 98 0 far98_6Cuts = true := by decide +kernel

def far98_7Hard : List Nat := []

def far98_7Cuts : Marks := [([], []),
  ([], [(8161812, 1103231210, 13), (8353454, 1103237246, 2)])]

theorem far98_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 34 98 19 14 14 [(0, 14)] far98_7Hard far98_7Cuts 14 16 =
  true := by decide +kernel

theorem far98_7Table : hardAll false 98 0 far98_7Hard = true := by decide +kernel

theorem far98_7Codes : codes false 98 0 far98_7Cuts = true := by decide +kernel

def far99_0Hard : List Nat := []

def far99_0Cuts : Marks := [([], [(56353, 1103241857, 28), (117654, 1103245648, 24), (393633, 1103262389, 7), (522920, 1103270051, 0)]),
  ([], [(711988, 1103281057, 20), (765835, 1103284150, 17), (793412, 1103285728, 15)])]

theorem far99_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 35 99 19 14 14 [(0, 14)] far99_0Hard far99_0Cuts 0 2 = true
  := by decide +kernel

theorem far99_0Table : hardAll false 99 0 far99_0Hard = true := by decide +kernel

theorem far99_0Codes : codes false 99 0 far99_0Cuts = true := by decide +kernel

def far99_1Hard : List Nat := []

def far99_1Cuts : Marks := [([], []),
  ([], [(1768179, 1103338626, 20), (2051647, 1103353057, 2)])]

theorem far99_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 35 99 19 14 14 [(0, 14)] far99_1Hard far99_1Cuts 2 4 = true
  := by decide +kernel

theorem far99_1Table : hardAll false 99 0 far99_1Hard = true := by decide +kernel

theorem far99_1Codes : codes false 99 0 far99_1Cuts = true := by decide +kernel

def far99_2Hard : List Nat := []

def far99_2Cuts : Marks := [([], []),
  ([], [(2793089, 1103389029, 21), (2832807, 1103390888, 19)])]

theorem far99_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 35 99 19 14 14 [(0, 14)] far99_2Hard far99_2Cuts 4 6 = true
  := by decide +kernel

theorem far99_2Table : hardAll false 99 0 far99_2Hard = true := by decide +kernel

theorem far99_2Codes : codes false 99 0 far99_2Cuts = true := by decide +kernel

def far99_3Hard : List Nat := []

def far99_3Cuts : Marks := [([], []),
  ([], [(3825065, 1103435312, 22), (4083930, 1103446307, 6)])]

theorem far99_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 35 99 19 14 14 [(0, 14)] far99_3Hard far99_3Cuts 6 8 = true
  := by decide +kernel

theorem far99_3Table : hardAll false 99 0 far99_3Hard = true := by decide +kernel

theorem far99_3Codes : codes false 99 0 far99_3Cuts = true := by decide +kernel

def far99_4Hard : List Nat := []

def far99_4Cuts : Marks := [([], [(4577564, 1103466657, 8)]),
  ([], [])]

theorem far99_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 35 99 19 14 14 [(0, 14)] far99_4Hard far99_4Cuts 8 10 = true
  := by decide +kernel

theorem far99_4Table : hardAll false 99 0 far99_4Hard = true := by decide +kernel

theorem far99_4Codes : codes false 99 0 far99_4Cuts = true := by decide +kernel

def far99_5Hard : List Nat := []

def far99_5Cuts : Marks := [([], [(5679946, 1103509439, 5)]),
  ([], [(6098180, 1103524798, 11)])]

theorem far99_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 35 99 19 14 14 [(0, 14)] far99_5Hard far99_5Cuts 10 12 =
  true := by decide +kernel

theorem far99_5Table : hardAll false 99 0 far99_5Hard = true := by decide +kernel

theorem far99_5Codes : codes false 99 0 far99_5Cuts = true := by decide +kernel

def far99_6Hard : List Nat := []

def far99_6Cuts : Marks := [([], [(6620461, 1103543367, 11)]),
  ([], [])]

theorem far99_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 35 99 19 14 14 [(0, 14)] far99_6Hard far99_6Cuts 12 14 =
  true := by decide +kernel

theorem far99_6Table : hardAll false 99 0 far99_6Hard = true := by decide +kernel

theorem far99_6Codes : codes false 99 0 far99_6Cuts = true := by decide +kernel

def far99_7Hard : List Nat := []

def far99_7Cuts : Marks := [([], []),
  ([], [(8008423, 1103589738, 23), (8031019, 1103590459, 21), (8230907, 1103596803, 9)])]

theorem far99_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 35 99 19 14 14 [(0, 14)] far99_7Hard far99_7Cuts 14 16 =
  true := by decide +kernel

theorem far99_7Table : hardAll false 99 0 far99_7Hard = true := by decide +kernel

theorem far99_7Codes : codes false 99 0 far99_7Cuts = true := by decide +kernel

def far100_0Hard : List Nat := []

def far100_0Cuts : Marks := [([], [(141997, 1103610555, 23), (176512, 1103612672, 21), (425118, 1103627674, 6), (463851, 1103629972, 3)]),
  ([], [(597719, 1103637841, 27), (705815, 1103644111, 20), (951809, 1103658104, 5)])]

theorem far100_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 36 100 19 14 14 [(0, 14)] far100_0Hard far100_0Cuts 0 2 =
  true := by decide +kernel

theorem far100_0Table : hardAll false 100 0 far100_0Hard = true := by decide +kernel

theorem far100_0Codes : codes false 100 0 far100_0Cuts = true := by decide +kernel

def far100_1Hard : List Nat := []

def far100_1Cuts : Marks := [([], [(1096945, 1103666187, 29), (1376643, 1103681424, 11), (1446421, 1103685157, 7)]),
  ([], [(1729281, 1103700022, 22)])]

theorem far100_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 36 100 19 14 14 [(0, 14)] far100_1Hard far100_1Cuts 2 4 =
  true := by decide +kernel

theorem far100_1Table : hardAll false 100 0 far100_1Hard = true := by decide +kernel

theorem far100_1Codes : codes false 100 0 far100_1Cuts = true := by decide +kernel

def far100_2Hard : List Nat := []

def far100_2Cuts : Marks := [([], [(2172160, 1103722484, 27)]),
  ([], [(2675647, 1103746901, 28), (2977589, 1103761017, 10)])]

theorem far100_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 36 100 19 14 14 [(0, 14)] far100_2Hard far100_2Cuts 4 6 =
  true := by decide +kernel

theorem far100_2Table : hardAll false 100 0 far100_2Hard = true := by decide +kernel

theorem far100_2Codes : codes false 100 0 far100_2Cuts = true := by decide +kernel

def far100_3Hard : List Nat := []

def far100_3Cuts : Marks := [([], []),
  ([], [(3858219, 1103800142, 20), (3968594, 1103804845, 13)])]

theorem far100_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 36 100 19 14 14 [(0, 14)] far100_3Hard far100_3Cuts 6 8 =
  true := by decide +kernel

theorem far100_3Table : hardAll false 100 0 far100_3Hard = true := by decide +kernel

theorem far100_3Codes : codes false 100 0 far100_3Cuts = true := by decide +kernel

def far100_4Hard : List Nat := []

def far100_4Cuts : Marks := [([], [(4379519, 1103821996, 20), (4460947, 1103825329, 15), (4622237, 1103831870, 5)]),
  ([], [])]

theorem far100_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 36 100 19 14 14 [(0, 14)] far100_4Hard far100_4Cuts 8 10 =
  true := by decide +kernel

theorem far100_4Table : hardAll false 100 0 far100_4Hard = true := by decide +kernel

theorem far100_4Codes : codes false 100 0 far100_4Cuts = true := by decide +kernel

def far100_5Hard : List Nat := []

def far100_5Cuts : Marks := [([], [(5513079, 1103866591, 15)]),
  ([], [(5919992, 1103881717, 22)])]

theorem far100_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 36 100 19 14 14 [(0, 14)] far100_5Hard far100_5Cuts 10 12 =
  true := by decide +kernel

theorem far100_5Table : hardAll false 100 0 far100_5Hard = true := by decide +kernel

theorem far100_5Codes : codes false 100 0 far100_5Cuts = true := by decide +kernel

def far100_6Hard : List Nat := []

def far100_6Cuts : Marks := [([], []),
  ([], [])]

theorem far100_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 36 100 19 14 14 [(0, 14)] far100_6Hard far100_6Cuts 12 14 =
  true := by decide +kernel

theorem far100_6Table : hardAll false 100 0 far100_6Hard = true := by decide +kernel

theorem far100_6Codes : codes false 100 0 far100_6Cuts = true := by decide +kernel

def far100_7Hard : List Nat := []

def far100_7Cuts : Marks := [([], [(7598408, 1103939870, 16), (7667593, 1103942134, 12), (7855681, 1103948239, 0)]),
  ([], [(8367878, 1103964516, 1)])]

theorem far100_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 36 100 19 14 14 [(0, 14)] far100_7Hard far100_7Cuts 14 16 =
  true := by decide +kernel

theorem far100_7Table : hardAll false 100 0 far100_7Hard = true := by decide +kernel

theorem far100_7Codes : codes false 100 0 far100_7Cuts = true := by decide +kernel

def far101_0Hard : List Nat := []

def far101_0Cuts : Marks := [([], [(71903, 1103969639, 27)]),
  ([], [(914884, 1104019436, 8)])]

theorem far101_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 37 101 19 14 14 [(0, 14)] far101_0Hard far101_0Cuts 0 2 =
  true := by decide +kernel

theorem far101_0Table : hardAll false 101 0 far101_0Hard = true := by decide +kernel

theorem far101_0Codes : codes false 101 0 far101_0Cuts = true := by decide +kernel

def far101_1Hard : List Nat := []

def far101_1Cuts : Marks := [([], [(1469733, 1104049807, 6)]),
  ([], [(1918871, 1104073165, 10), (2029994, 1104078786, 4), (2058888, 1104080238, 2)])]

theorem far101_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 37 101 19 14 14 [(0, 14)] far101_1Hard far101_1Cuts 2 4 =
  true := by decide +kernel

theorem far101_1Table : hardAll false 101 0 far101_1Hard = true := by decide +kernel

theorem far101_1Codes : codes false 101 0 far101_1Cuts = true := by decide +kernel

def far101_2Hard : List Nat := []

def far101_2Cuts : Marks := [([], []),
  ([], [(2638194, 1104108532, 30), (2732333, 1104112989, 25), (2814768, 1104116861, 20), (3052351, 1104127863, 5)])]

theorem far101_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 37 101 19 14 14 [(0, 14)] far101_2Hard far101_2Cuts 4 6 =
  true := by decide +kernel

theorem far101_2Table : hardAll false 101 0 far101_2Hard = true := by decide +kernel

theorem far101_2Codes : codes false 101 0 far101_2Cuts = true := by decide +kernel

def far101_3Hard : List Nat := []

def far101_3Cuts : Marks := [([], [(3269373, 1104137715, 24)]),
  ([], [(3701793, 1104156810, 30), (3841208, 1104162821, 21), (3899312, 1104165306, 18)])]

theorem far101_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 37 101 19 14 14 [(0, 14)] far101_3Hard far101_3Cuts 6 8 =
  true := by decide +kernel

theorem far101_3Table : hardAll false 101 0 far101_3Hard = true := by decide +kernel

theorem far101_3Codes : codes false 101 0 far101_3Cuts = true := by decide +kernel

def far101_4Hard : List Nat := []

def far101_4Cuts : Marks := [([], [(4310791, 1104182576, 24), (4575153, 1104193378, 8), (4585567, 1104193799, 8), (4641664, 1104196061, 4)]),
  ([], [])]

theorem far101_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 37 101 19 14 14 [(0, 14)] far101_4Hard far101_4Cuts 8 10 =
  true := by decide +kernel

theorem far101_4Table : hardAll false 101 0 far101_4Hard = true := by decide +kernel

theorem far101_4Codes : codes false 101 0 far101_4Cuts = true := by decide +kernel

def far101_5Hard : List Nat := []

def far101_5Cuts : Marks := [([], [(5585848, 1104232738, 11)]),
  ([], [])]

theorem far101_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 37 101 19 14 14 [(0, 14)] far101_5Hard far101_5Cuts 10 12 =
  true := by decide +kernel

theorem far101_5Table : hardAll false 101 0 far101_5Hard = true := by decide +kernel

theorem far101_5Codes : codes false 101 0 far101_5Cuts = true := by decide +kernel

def far101_6Hard : List Nat := []

def far101_6Cuts : Marks := [([], []),
  ([], [(6959183, 1104281884, 23)])]

theorem far101_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 37 101 19 14 14 [(0, 14)] far101_6Hard far101_6Cuts 12 14 =
  true := by decide +kernel

theorem far101_6Table : hardAll false 101 0 far101_6Hard = true := by decide +kernel

theorem far101_6Codes : codes false 101 0 far101_6Cuts = true := by decide +kernel

def far101_7Hard : List Nat := []

def far101_7Cuts : Marks := [([], [(7554475, 1104301836, 18), (7686354, 1104306154, 10)]),
  ([], [(7941678, 1104314417, 27)])]

theorem far101_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 37 101 19 14 14 [(0, 14)] far101_7Hard far101_7Cuts 14 16 =
  true := by decide +kernel

theorem far101_7Table : hardAll false 101 0 far101_7Hard = true := by decide +kernel

theorem far101_7Codes : codes false 101 0 far101_7Cuts = true := by decide +kernel

def far102_0Hard : List Nat := []

def far102_0Cuts : Marks := [([], [(366117, 1104350969, 9)]),
  ([], [(974596, 1104386199, 4)])]

theorem far102_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 38 102 19 14 14 [(0, 14)] far102_0Hard far102_0Cuts 0 2 =
  true := by decide +kernel

theorem far102_0Table : hardAll false 102 0 far102_0Hard = true := by decide +kernel

theorem far102_0Codes : codes false 102 0 far102_0Cuts = true := by decide +kernel

def far102_1Hard : List Nat := [1142620]

def far102_1Cuts : Marks := [([], []),
  ([], [(1635131, 1104421939, 28)])]

theorem far102_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 38 102 19 14 14 [(0, 14)] far102_1Hard far102_1Cuts 2 4 =
  true := by decide +kernel

theorem far102_1Table : hardAll false 102 0 far102_1Hard = true := by decide +kernel

theorem far102_1Codes : codes false 102 0 far102_1Cuts = true := by decide +kernel

def far102_2Hard : List Nat := [2900726]

def far102_2Cuts : Marks := [([], [(2469978, 1104463882, 9)]),
  ([], [(2968000, 1104487393, 10), (3142331, 1104495380, 0)])]

theorem far102_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 38 102 19 14 14 [(0, 14)] far102_2Hard far102_2Cuts 4 6 =
  true := by decide +kernel

theorem far102_2Table : hardAll false 102 0 far102_2Hard = true := by decide +kernel

theorem far102_2Codes : codes false 102 0 far102_2Cuts = true := by decide +kernel

end AsIf.Digamma
