import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades far102, far103, far104, far105, far106, far107, far108, far109. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def far102_3Hard : List Nat := []

def far102_3Cuts : Marks := [([], [(3263332, 1104500852, 24)]),
  ([], [])]

theorem far102_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 38 102 19 14 14 [(0, 14)] far102_3Hard far102_3Cuts 6 8 =
  true := by decide +kernel

theorem far102_3Table : hardAll false 102 0 far102_3Hard = true := by decide +kernel

theorem far102_3Codes : codes false 102 0 far102_3Cuts = true := by decide +kernel

def far102_4Hard : List Nat := []

def far102_4Cuts : Marks := [([], [(4279758, 1104544702, 26)]),
  ([], [(5152496, 1104579631, 5)])]

theorem far102_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 38 102 19 14 14 [(0, 14)] far102_4Hard far102_4Cuts 8 10 =
  true := by decide +kernel

theorem far102_4Table : hardAll false 102 0 far102_4Hard = true := by decide +kernel

theorem far102_4Codes : codes false 102 0 far102_4Cuts = true := by decide +kernel

def far102_5Hard : List Nat := []

def far102_5Cuts : Marks := [([], []),
  ([], [(5792417, 1104603839, 30)])]

theorem far102_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 38 102 19 14 14 [(0, 14)] far102_5Hard far102_5Cuts 10 12 =
  true := by decide +kernel

theorem far102_5Table : hardAll false 102 0 far102_5Hard = true := by decide +kernel

theorem far102_5Codes : codes false 102 0 far102_5Cuts = true := by decide +kernel

def far102_6Hard : List Nat := []

def far102_6Cuts : Marks := [([], [(6606433, 1104633102, 12)]),
  ([], [(6983536, 1104646125, 21), (7333975, 1104657942, 0)])]

theorem far102_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 38 102 19 14 14 [(0, 14)] far102_6Hard far102_6Cuts 12 14 =
  true := by decide +kernel

theorem far102_6Table : hardAll false 102 0 far102_6Hard = true := by decide +kernel

theorem far102_6Codes : codes false 102 0 far102_6Cuts = true := by decide +kernel

def far102_7Hard : List Nat := []

def far102_7Cuts : Marks := [([], [(7851917, 1104674935, 0)]),
  ([], [])]

theorem far102_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 38 102 19 14 14 [(0, 14)] far102_7Hard far102_7Cuts 14 16 =
  true := by decide +kernel

theorem far102_7Table : hardAll false 102 0 far102_7Hard = true := by decide +kernel

theorem far102_7Codes : codes false 102 0 far102_7Cuts = true := by decide +kernel

def far103_0Hard : List Nat := []

def far103_0Cuts : Marks := [([], [(116048, 1104699184, 24), (140545, 1104700692, 23)]),
  ([], [])]

theorem far103_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 39 103 19 14 14 [(0, 14)] far103_0Hard far103_0Cuts 0 2 =
  true := by decide +kernel

theorem far103_0Table : hardAll false 103 0 far103_0Hard = true := by decide +kernel

theorem far103_0Codes : codes false 103 0 far103_0Cuts = true := by decide +kernel

def far103_1Hard : List Nat := []

def far103_1Cuts : Marks := [([], [(1067009, 1104754757, 30), (1295102, 1104767254, 16), (1413961, 1104773650, 9), (1568329, 1104781842, 0)]),
  ([], [(1883534, 1104798182, 13), (1966884, 1104802419, 7)])]

theorem far103_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 39 103 19 14 14 [(0, 14)] far103_1Hard far103_1Cuts 2 4 =
  true := by decide +kernel

theorem far103_1Table : hardAll false 103 0 far103_1Hard = true := by decide +kernel

theorem far103_1Codes : codes false 103 0 far103_1Cuts = true := by decide +kernel

def far103_2Hard : List Nat := []

def far103_2Cuts : Marks := [([], [(2218950, 1104815028, 24)]),
  ([], [(2848528, 1104845256, 18)])]

theorem far103_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 39 103 19 14 14 [(0, 14)] far103_2Hard far103_2Cuts 4 6 =
  true := by decide +kernel

theorem far103_2Table : hardAll false 103 0 far103_2Hard = true := by decide +kernel

theorem far103_2Codes : codes false 103 0 far103_2Cuts = true := by decide +kernel

def far103_3Hard : List Nat := []

def far103_3Cuts : Marks := [([], [(3517380, 1104875570, 9)]),
  ([], [(4020763, 1104897280, 10)])]

theorem far103_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 39 103 19 14 14 [(0, 14)] far103_3Hard far103_3Cuts 6 8 =
  true := by decide +kernel

theorem far103_3Table : hardAll false 103 0 far103_3Hard = true := by decide +kernel

theorem far103_3Codes : codes false 103 0 far103_3Cuts = true := by decide +kernel

def far103_4Hard : List Nat := []

def far103_4Cuts : Marks := [([], [(4239741, 1104906451, 29), (4612085, 1104921686, 6)]),
  ([], [(5160744, 1104943358, 5), (5223040, 1104945764, 1)])]

theorem far103_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 39 103 19 14 14 [(0, 14)] far103_4Hard far103_4Cuts 8 10 =
  true := by decide +kernel

theorem far103_4Table : hardAll false 103 0 far103_4Hard = true := by decide +kernel

theorem far103_4Codes : codes false 103 0 far103_4Cuts = true := by decide +kernel

def far103_5Hard : List Nat := []

def far103_5Cuts : Marks := [([], []),
  ([], [(5872468, 1104970200, 25), (5889751, 1104970835, 24), (5952499, 1104973133, 20), (6117867, 1104979144, 10), (6140213, 1104979952, 9)])]

theorem far103_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 39 103 19 14 14 [(0, 14)] far103_5Hard far103_5Cuts 10 12 =
  true := by decide +kernel

theorem far103_5Table : hardAll false 103 0 far103_5Hard = true := by decide +kernel

theorem far103_5Codes : codes false 103 0 far103_5Cuts = true := by decide +kernel

def far103_6Hard : List Nat := []

def far103_6Cuts : Marks := [([], [(6300011, 1104985687, 31), (6557584, 1104994800, 15), (6665043, 1104998556, 9), (6666852, 1104998619, 9)]),
  ([], [(7267310, 1105019124, 4), (7268833, 1105019174, 4)])]

theorem far103_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 39 103 19 14 14 [(0, 14)] far103_6Hard far103_6Cuts 12 14 =
  true := by decide +kernel

theorem far103_6Table : hardAll false 103 0 far103_6Hard = true := by decide +kernel

theorem far103_6Codes : codes false 103 0 far103_6Cuts = true := by decide +kernel

def far103_7Hard : List Nat := []

def far103_7Cuts : Marks := [([], [(7450860, 1105025234, 25)]),
  ([], [(8131417, 1105047290, 15)])]

theorem far103_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 39 103 19 14 14 [(0, 14)] far103_7Hard far103_7Cuts 14 16 =
  true := by decide +kernel

theorem far103_7Table : hardAll false 103 0 far103_7Hard = true := by decide +kernel

theorem far103_7Codes : codes false 103 0 far103_7Cuts = true := by decide +kernel

def far104_0Hard : List Nat := []

def far104_0Cuts : Marks := [([], [(306549, 1105074207, 13), (344078, 1105076466, 10), (354411, 1105077085, 10), (413543, 1105080620, 6), (441406, 1105082277, 5)]),
  ([], [(596725, 1105091419, 27), (625804, 1105093113, 25), (988903, 1105113816, 3)])]

theorem far104_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 40 104 19 14 14 [(0, 14)] far104_0Hard far104_0Cuts 0 2 =
  true := by decide +kernel

theorem far104_0Table : hardAll false 104 0 far104_0Hard = true := by decide +kernel

theorem far104_0Codes : codes false 104 0 far104_0Cuts = true := by decide +kernel

def far104_1Hard : List Nat := []

def far104_1Cuts : Marks := [([], [(1507671, 1105142047, 3), (1566150, 1105145136, 0)]),
  ([], [(1614857, 1105147694, 29)])]

theorem far104_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 40 104 19 14 14 [(0, 14)] far104_1Hard far104_1Cuts 2 4 =
  true := by decide +kernel

theorem far104_1Table : hardAll false 104 0 far104_1Hard = true := by decide +kernel

theorem far104_1Codes : codes false 104 0 far104_1Cuts = true := by decide +kernel

def far104_2Hard : List Nat := []

def far104_2Cuts : Marks := [([], [(2425035, 1105188524, 11), (2608238, 1105197332, 0)]),
  ([], [])]

theorem far104_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 40 104 19 14 14 [(0, 14)] far104_2Hard far104_2Cuts 4 6 =
  true := by decide +kernel

theorem far104_2Table : hardAll false 104 0 far104_2Hard = true := by decide +kernel

theorem far104_2Codes : codes false 104 0 far104_2Cuts = true := by decide +kernel

def far104_3Hard : List Nat := []

def far104_3Cuts : Marks := [([], [(3329872, 1105230656, 20)]),
  ([], [(4021266, 1105260710, 10)])]

theorem far104_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 40 104 19 14 14 [(0, 14)] far104_3Hard far104_3Cuts 6 8 =
  true := by decide +kernel

theorem far104_3Table : hardAll false 104 0 far104_3Hard = true := by decide +kernel

theorem far104_3Codes : codes false 104 0 far104_3Cuts = true := by decide +kernel

def far104_4Hard : List Nat := []

def far104_4Cuts : Marks := [([], [(4511042, 1105281004, 12)]),
  ([], [(4809646, 1105293003, 26), (4887637, 1105296091, 21)])]

theorem far104_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 40 104 19 14 14 [(0, 14)] far104_4Hard far104_4Cuts 8 10 =
  true := by decide +kernel

theorem far104_4Table : hardAll false 104 0 far104_4Hard = true := by decide +kernel

theorem far104_4Codes : codes false 104 0 far104_4Cuts = true := by decide +kernel

def far104_5Hard : List Nat := []

def far104_5Cuts : Marks := [([], [(5480186, 1105318985, 17), (5733992, 1105328492, 2)]),
  ([], [(5778994, 1105330160, 31), (6224652, 1105346398, 4)])]

theorem far104_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 40 104 19 14 14 [(0, 14)] far104_5Hard far104_5Cuts 10 12 =
  true := by decide +kernel

theorem far104_5Table : hardAll false 104 0 far104_5Hard = true := by decide +kernel

theorem far104_5Codes : codes false 104 0 far104_5Cuts = true := by decide +kernel

def far104_6Hard : List Nat := []

def far104_6Cuts : Marks := [([], [(6374759, 1105351757, 26)]),
  ([], [])]

theorem far104_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 40 104 19 14 14 [(0, 14)] far104_6Hard far104_6Cuts 12 14 =
  true := by decide +kernel

theorem far104_6Table : hardAll false 104 0 far104_6Hard = true := by decide +kernel

theorem far104_6Codes : codes false 104 0 far104_6Cuts = true := by decide +kernel

def far104_7Hard : List Nat := []

def far104_7Cuts : Marks := [([], [(7777975, 1105399361, 5), (7852676, 1105401777, 0)]),
  ([], [(8144948, 1105411128, 14)])]

theorem far104_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 40 104 19 14 14 [(0, 14)] far104_7Hard far104_7Cuts 14 16 =
  true := by decide +kernel

theorem far104_7Table : hardAll false 104 0 far104_7Hard = true := by decide +kernel

theorem far104_7Codes : codes false 104 0 far104_7Cuts = true := by decide +kernel

def far105_0Hard : List Nat := []

def far105_0Cuts : Marks := [([], [(289587, 1105436592, 14), (365278, 1105441145, 9), (492589, 1105448716, 1)]),
  ([], [(645103, 1105457643, 24), (961207, 1105475675, 5)])]

theorem far105_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 41 105 19 14 14 [(0, 14)] far105_0Hard far105_0Cuts 0 2 =
  true := by decide +kernel

theorem far105_0Table : hardAll false 105 0 far105_0Hard = true := by decide +kernel

theorem far105_0Codes : codes false 105 0 far105_0Cuts = true := by decide +kernel

def far105_1Hard : List Nat := []

def far105_1Cuts : Marks := [([], [(1569725, 1105508732, 0)]),
  ([], [])]

theorem far105_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 41 105 19 14 14 [(0, 14)] far105_1Hard far105_1Cuts 2 4 =
  true := by decide +kernel

theorem far105_1Table : hardAll false 105 0 far105_1Hard = true := by decide +kernel

theorem far105_1Codes : codes false 105 0 far105_1Cuts = true := by decide +kernel

def far105_2Hard : List Nat := []

def far105_2Cuts : Marks := [([], []),
  ([], [(3013313, 1105579706, 8)])]

theorem far105_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 41 105 19 14 14 [(0, 14)] far105_2Hard far105_2Cuts 4 6 =
  true := by decide +kernel

theorem far105_2Table : hardAll false 105 0 far105_2Hard = true := by decide +kernel

theorem far105_2Codes : codes false 105 0 far105_2Cuts = true := by decide +kernel

def far105_3Hard : List Nat := []

def far105_3Cuts : Marks := [([], [(3426924, 1105598388, 14), (3588363, 1105605503, 4)]),
  ([], [])]

theorem far105_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 41 105 19 14 14 [(0, 14)] far105_3Hard far105_3Cuts 6 8 =
  true := by decide +kernel

theorem far105_3Table : hardAll false 105 0 far105_3Hard = true := by decide +kernel

theorem far105_3Codes : codes false 105 0 far105_3Cuts = true := by decide +kernel

def far105_4Hard : List Nat := []

def far105_4Cuts : Marks := [([], [(4227908, 1105632777, 29), (4411297, 1105640343, 18), (4416889, 1105640573, 18)]),
  ([], [])]

theorem far105_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 41 105 19 14 14 [(0, 14)] far105_4Hard far105_4Cuts 8 10 =
  true := by decide +kernel

theorem far105_4Table : hardAll false 105 0 far105_4Hard = true := by decide +kernel

theorem far105_4Codes : codes false 105 0 far105_4Cuts = true := by decide +kernel

def far105_5Hard : List Nat := []

def far105_5Cuts : Marks := [([], [(5506485, 1105683387, 15)]),
  ([], [(6036982, 1105703031, 15)])]

theorem far105_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 41 105 19 14 14 [(0, 14)] far105_5Hard far105_5Cuts 10 12 =
  true := by decide +kernel

theorem far105_5Table : hardAll false 105 0 far105_5Hard = true := by decide +kernel

theorem far105_5Codes : codes false 105 0 far105_5Cuts = true := by decide +kernel

def far105_6Hard : List Nat := []

def far105_6Cuts : Marks := [([], [(6678271, 1105725834, 8), (6700070, 1105726592, 7)]),
  ([], [])]

theorem far105_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 41 105 19 14 14 [(0, 14)] far105_6Hard far105_6Cuts 12 14 =
  true := by decide +kernel

theorem far105_6Table : hardAll false 105 0 far105_6Hard = true := by decide +kernel

theorem far105_6Codes : codes false 105 0 far105_6Cuts = true := by decide +kernel

def far105_7Hard : List Nat := []

def far105_7Cuts : Marks := [([], [(7577755, 1105756236, 17)]),
  ([], [(7907172, 1105766942, 29)])]

theorem far105_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 41 105 19 14 14 [(0, 14)] far105_7Hard far105_7Cuts 14 16 =
  true := by decide +kernel

theorem far105_7Table : hardAll false 105 0 far105_7Hard = true := by decide +kernel

theorem far105_7Codes : codes false 105 0 far105_7Cuts = true := by decide +kernel

def far106_0Hard : List Nat := []

def far106_0Cuts : Marks := [([], []),
  ([], [(768066, 1105828140, 17), (975882, 1105839905, 4)])]

theorem far106_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 42 106 19 14 14 [(0, 14)] far106_0Hard far106_0Cuts 0 2 =
  true := by decide +kernel

theorem far106_0Table : hardAll false 106 0 far106_0Hard = true := by decide +kernel

theorem far106_0Codes : codes false 106 0 far106_0Cuts = true := by decide +kernel

def far106_1Hard : List Nat := []

def far106_1Cuts : Marks := [([], [(1506548, 1105868805, 4)]),
  ([], [(1671254, 1105877460, 25), (1681928, 1105878015, 25)])]

theorem far106_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 42 106 19 14 14 [(0, 14)] far106_1Hard far106_1Cuts 2 4 =
  true := by decide +kernel

theorem far106_1Table : hardAll false 106 0 far106_1Hard = true := by decide +kernel

theorem far106_1Codes : codes false 106 0 far106_1Cuts = true := by decide +kernel

def far106_2Hard : List Nat := []

def far106_2Cuts : Marks := [([], [(2573339, 1105922484, 2)]),
  ([], [(2909364, 1105938314, 14), (2936311, 1105939562, 12), (3119261, 1105947964, 1)])]

theorem far106_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 42 106 19 14 14 [(0, 14)] far106_2Hard far106_2Cuts 4 6 =
  true := by decide +kernel

theorem far106_2Table : hardAll false 106 0 far106_2Hard = true := by decide +kernel

theorem far106_2Codes : codes false 106 0 far106_2Cuts = true := by decide +kernel

def far106_3Hard : List Nat := []

def far106_3Cuts : Marks := [([], [(3338089, 1105957840, 20), (3472835, 1105963830, 12), (3481322, 1105964205, 11)]),
  ([], [(3927522, 1105983552, 16)])]

theorem far106_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 42 106 19 14 14 [(0, 14)] far106_3Hard far106_3Cuts 6 8 =
  true := by decide +kernel

theorem far106_3Table : hardAll false 106 0 far106_3Hard = true := by decide +kernel

theorem far106_3Codes : codes false 106 0 far106_3Cuts = true := by decide +kernel

def far106_4Hard : List Nat := []

def far106_4Cuts : Marks := [([], [(4251977, 1105997185, 28), (4306559, 1105999444, 25), (4576915, 1106010493, 8)]),
  ([], [(4841239, 1106021073, 24), (5043070, 1106029012, 12)])]

theorem far106_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 42 106 19 14 14 [(0, 14)] far106_4Hard far106_4Cuts 8 10 =
  true := by decide +kernel

theorem far106_4Table : hardAll false 106 0 far106_4Hard = true := by decide +kernel

theorem far106_4Codes : codes false 106 0 far106_4Cuts = true := by decide +kernel

def far106_5Hard : List Nat := []

def far106_5Cuts : Marks := [([], [(5290755, 1106038591, 29), (5393758, 1106042525, 22), (5532648, 1106047782, 14)]),
  ([], [(5913130, 1106061918, 23)])]

theorem far106_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 42 106 19 14 14 [(0, 14)] far106_5Hard far106_5Cuts 10 12 =
  true := by decide +kernel

theorem far106_5Table : hardAll false 106 0 far106_5Hard = true := by decide +kernel

theorem far106_5Codes : codes false 106 0 far106_5Cuts = true := by decide +kernel

def far106_6Hard : List Nat := []

def far106_6Cuts : Marks := [([], [(6597741, 1106086433, 13), (6678192, 1106089241, 8)]),
  ([], [(7067709, 1106102623, 16), (7162454, 1106105827, 10), (7199337, 1106107069, 8)])]

theorem far106_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 42 106 19 14 14 [(0, 14)] far106_6Hard far106_6Cuts 12 14 =
  true := by decide +kernel

theorem far106_6Table : hardAll false 106 0 far106_6Hard = true := by decide +kernel

theorem far106_6Codes : codes false 106 0 far106_6Cuts = true := by decide +kernel

def far106_7Hard : List Nat := []

def far106_7Cuts : Marks := [([], [(7499507, 1106117069, 22)]),
  ([], [])]

theorem far106_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 42 106 19 14 14 [(0, 14)] far106_7Hard far106_7Cuts 14 16 =
  true := by decide +kernel

theorem far106_7Table : hardAll false 106 0 far106_7Hard = true := by decide +kernel

theorem far106_7Codes : codes false 106 0 far106_7Cuts = true := by decide +kernel

def far107_0Hard : List Nat := []

def far107_0Cuts : Marks := [([], [(258780, 1106161546, 16)]),
  ([], [(545402, 1106178641, 30), (599189, 1106181789, 27)])]

theorem far107_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 43 107 19 14 14 [(0, 14)] far107_0Hard far107_0Cuts 0 2 =
  true := by decide +kernel

theorem far107_0Table : hardAll false 107 0 far107_0Hard = true := by decide +kernel

theorem far107_0Codes : codes false 107 0 far107_0Cuts = true := by decide +kernel

def far107_1Hard : List Nat := []

def far107_1Cuts : Marks := [([], [(1382936, 1106225623, 11)]),
  ([], [(1597314, 1106237000, 30), (1725591, 1106243692, 22)])]

theorem far107_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 43 107 19 14 14 [(0, 14)] far107_1Hard far107_1Cuts 2 4 =
  true := by decide +kernel

theorem far107_1Table : hardAll false 107 0 far107_1Hard = true := by decide +kernel

theorem far107_1Codes : codes false 107 0 far107_1Cuts = true := by decide +kernel

def far107_2Hard : List Nat := []

def far107_2Cuts : Marks := [([], [(2616500, 1106287952, 0)]),
  ([], [(2716976, 1106292718, 26), (3091709, 1106310117, 3)])]

theorem far107_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 43 107 19 14 14 [(0, 14)] far107_2Hard far107_2Cuts 4 6 =
  true := by decide +kernel

theorem far107_2Table : hardAll false 107 0 far107_2Hard = true := by decide +kernel

theorem far107_2Codes : codes false 107 0 far107_2Cuts = true := by decide +kernel

def far107_3Hard : List Nat := []

def far107_3Cuts : Marks := [([], [(3451390, 1106326291, 13)]),
  ([], [(3748940, 1106339304, 27), (3816798, 1106342226, 23), (4135947, 1106355760, 3)])]

theorem far107_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 43 107 19 14 14 [(0, 14)] far107_3Hard far107_3Cuts 6 8 =
  true := by decide +kernel

theorem far107_3Table : hardAll false 107 0 far107_3Hard = true := by decide +kernel

theorem far107_3Codes : codes false 107 0 far107_3Cuts = true := by decide +kernel

def far107_4Hard : List Nat := []

def far107_4Cuts : Marks := [([], [(4540644, 1106372432, 10), (4585728, 1106374257, 8), (4604326, 1106375008, 6), (4629380, 1106376019, 5)]),
  ([], [(4803524, 1106382985, 26), (4863849, 1106385378, 23)])]

theorem far107_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 43 107 19 14 14 [(0, 14)] far107_4Hard far107_4Cuts 8 10 =
  true := by decide +kernel

theorem far107_4Table : hardAll false 107 0 far107_4Hard = true := by decide +kernel

theorem far107_4Codes : codes false 107 0 far107_4Cuts = true := by decide +kernel

def far107_5Hard : List Nat := []

def far107_5Cuts : Marks := [([], [(5260477, 1106400839, 30), (5561574, 1106412279, 12), (5606774, 1106413975, 9), (5704843, 1106417635, 3)]),
  ([], [(6086276, 1106431637, 12)])]

theorem far107_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 43 107 19 14 14 [(0, 14)] far107_5Hard far107_5Cuts 10 12 =
  true := by decide +kernel

theorem far107_5Table : hardAll false 107 0 far107_5Hard = true := by decide +kernel

theorem far107_5Codes : codes false 107 0 far107_5Cuts = true := by decide +kernel

def far107_6Hard : List Nat := []

def far107_6Cuts : Marks := [([], [(6383343, 1106442288, 26), (6485662, 1106445906, 20)]),
  ([], [(7251074, 1106472214, 5), (7269968, 1106472848, 4)])]

theorem far107_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 43 107 19 14 14 [(0, 14)] far107_6Hard far107_6Cuts 12 14 =
  true := by decide +kernel

theorem far107_6Table : hardAll false 107 0 far107_6Hard = true := by decide +kernel

theorem far107_6Codes : codes false 107 0 far107_6Cuts = true := by decide +kernel

def far107_7Hard : List Nat := []

def far107_7Cuts : Marks := [([], [(7691644, 1106486780, 10)]),
  ([], [])]

theorem far107_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 43 107 19 14 14 [(0, 14)] far107_7Hard far107_7Cuts 14 16 =
  true := by decide +kernel

theorem far107_7Table : hardAll false 107 0 far107_7Hard = true := by decide +kernel

theorem far107_7Codes : codes false 107 0 far107_7Cuts = true := by decide +kernel

def far108_0Hard : List Nat := []

def far108_0Cuts : Marks := [([], [(411579, 1106534137, 6), (418094, 1106534525, 6)]),
  ([], [(581947, 1106544190, 28)])]

theorem far108_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 44 108 19 14 14 [(0, 14)] far108_0Hard far108_0Cuts 0 2 =
  true := by decide +kernel

theorem far108_0Table : hardAll false 108 0 far108_0Hard = true := by decide +kernel

theorem far108_0Codes : codes false 108 0 far108_0Cuts = true := by decide +kernel

def far108_1Hard : List Nat := []

def far108_1Cuts : Marks := [([], []),
  ([], [(1679921, 1106604729, 25)])]

theorem far108_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 44 108 19 14 14 [(0, 14)] far108_1Hard far108_1Cuts 2 4 =
  true := by decide +kernel

theorem far108_1Table : hardAll false 108 0 far108_1Hard = true := by decide +kernel

theorem far108_1Codes : codes false 108 0 far108_1Cuts = true := by decide +kernel

def far108_2Hard : List Nat := []

def far108_2Cuts : Marks := [([], [(2103375, 1106626328, 31), (2124208, 1106627368, 30), (2194906, 1106630881, 26)]),
  ([], [(3134603, 1106675480, 0)])]

theorem far108_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 44 108 19 14 14 [(0, 14)] far108_2Hard far108_2Cuts 4 6 =
  true := by decide +kernel

theorem far108_2Table : hardAll false 108 0 far108_2Hard = true := by decide +kernel

theorem far108_2Codes : codes false 108 0 far108_2Cuts = true := by decide +kernel

def far108_3Hard : List Nat := []

def far108_3Cuts : Marks := [([], [(3483190, 1106691105, 11)]),
  ([], [(3744710, 1106702530, 27), (3912579, 1106709733, 17)])]

theorem far108_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 44 108 19 14 14 [(0, 14)] far108_3Hard far108_3Cuts 6 8 =
  true := by decide +kernel

theorem far108_3Table : hardAll false 108 0 far108_3Hard = true := by decide +kernel

theorem far108_3Codes : codes false 108 0 far108_3Cuts = true := by decide +kernel

def far108_4Hard : List Nat := []

def far108_4Cuts : Marks := [([], []),
  ([], [(4802071, 1106746337, 26), (4988166, 1106753681, 15), (5139524, 1106759581, 6), (5161345, 1106760426, 4), (5206804, 1106762182, 2)])]

theorem far108_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 44 108 19 14 14 [(0, 14)] far108_4Hard far108_4Cuts 8 10 =
  true := by decide +kernel

theorem far108_4Table : hardAll false 108 0 far108_4Hard = true := by decide +kernel

theorem far108_4Codes : codes false 108 0 far108_4Cuts = true := by decide +kernel

def far108_5Hard : List Nat := []

def far108_5Cuts : Marks := [([], [(5281222, 1106765043, 29), (5614444, 1106777671, 9)]),
  ([], [])]

theorem far108_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 44 108 19 14 14 [(0, 14)] far108_5Hard far108_5Cuts 10 12 =
  true := by decide +kernel

theorem far108_5Table : hardAll false 108 0 far108_5Hard = true := by decide +kernel

theorem far108_5Codes : codes false 108 0 far108_5Cuts = true := by decide +kernel

def far108_6Hard : List Nat := []

def far108_6Cuts : Marks := [([], [(6763077, 1106819003, 3)]),
  ([], [(7000742, 1106827164, 20)])]

theorem far108_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 44 108 19 14 14 [(0, 14)] far108_6Hard far108_6Cuts 12 14 =
  true := by decide +kernel

theorem far108_6Table : hardAll false 108 0 far108_6Hard = true := by decide +kernel

theorem far108_6Codes : codes false 108 0 far108_6Cuts = true := by decide +kernel

def far108_7Hard : List Nat := []

def far108_7Cuts : Marks := [([], [(7390560, 1106840279, 28)]),
  ([], [(7934259, 1106858040, 27), (7936781, 1106858120, 27), (7989427, 1106859809, 24)])]

theorem far108_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 44 108 19 14 14 [(0, 14)] far108_7Hard far108_7Cuts 14 16 =
  true := by decide +kernel

theorem far108_7Table : hardAll false 108 0 far108_7Hard = true := by decide +kernel

theorem far108_7Codes : codes false 108 0 far108_7Cuts = true := by decide +kernel

def far109_0Hard : List Nat := []

def far109_0Cuts : Marks := [([], []),
  ([], [(811881, 1106920868, 14)])]

theorem far109_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 45 109 19 14 14 [(0, 14)] far109_0Hard far109_0Cuts 0 2 =
  true := by decide +kernel

theorem far109_0Table : hardAll false 109 0 far109_0Hard = true := by decide +kernel

theorem far109_0Codes : codes false 109 0 far109_0Cuts = true := by decide +kernel

def far109_1Hard : List Nat := []

def far109_1Cuts : Marks := [([], [(1300654, 1106948006, 16), (1484147, 1106957843, 5)]),
  ([], [(2053569, 1106987241, 2)])]

theorem far109_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 45 109 19 14 14 [(0, 14)] far109_1Hard far109_1Cuts 2 4 =
  true := by decide +kernel

theorem far109_1Table : hardAll false 109 0 far109_1Hard = true := by decide +kernel

theorem far109_1Codes : codes false 109 0 far109_1Cuts = true := by decide +kernel

def far109_2Hard : List Nat := []

def far109_2Cuts : Marks := [([], [(2156767, 1106992398, 28), (2166426, 1106992878, 27), (2608537, 1107014391, 0)]),
  ([], [(3047944, 1107034931, 5)])]

theorem far109_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 45 109 19 14 14 [(0, 14)] far109_2Hard far109_2Cuts 4 6 =
  true := by decide +kernel

theorem far109_2Table : hardAll false 109 0 far109_2Hard = true := by decide +kernel

theorem far109_2Codes : codes false 109 0 far109_2Cuts = true := by decide +kernel

def far109_3Hard : List Nat := []

def far109_3Cuts : Marks := [([], []),
  ([], [(3844591, 1107070237, 21), (4028754, 1107078070, 10), (4164778, 1107083783, 1)])]

theorem far109_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 45 109 19 14 14 [(0, 14)] far109_3Hard far109_3Cuts 6 8 =
  true := by decide +kernel

theorem far109_3Table : hardAll false 109 0 far109_3Hard = true := by decide +kernel

theorem far109_3Codes : codes false 109 0 far109_3Cuts = true := by decide +kernel

def far109_4Hard : List Nat := []

def far109_4Cuts : Marks := [([], [(4217685, 1107085988, 30), (4385810, 1107092934, 20)]),
  ([], [(5027087, 1107118614, 13)])]

theorem far109_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 45 109 19 14 14 [(0, 14)] far109_4Hard far109_4Cuts 8 10 =
  true := by decide +kernel

theorem far109_4Table : hardAll false 109 0 far109_4Hard = true := by decide +kernel

theorem far109_4Codes : codes false 109 0 far109_4Cuts = true := by decide +kernel

def far109_5Hard : List Nat := []

def far109_5Cuts : Marks := [([], [(5541566, 1107138344, 13), (5548848, 1107138618, 13)]),
  ([], [(6251190, 1107164394, 2)])]

theorem far109_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 45 109 19 14 14 [(0, 14)] far109_5Hard far109_5Cuts 10 12 =
  true := by decide +kernel

theorem far109_5Table : hardAll false 109 0 far109_5Hard = true := by decide +kernel

theorem far109_5Codes : codes false 109 0 far109_5Cuts = true := by decide +kernel

end AsIf.Digamma
