import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades far109, far110, far111, far112, far113, far114, far115, far116, far117, far118, far119, far120, far121, far122. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def far109_6Hard : List Nat := []

def far109_6Cuts : Marks := [([], [(6344976, 1107167742, 28), (6688534, 1107179826, 7)]),
  ([], [])]

theorem far109_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 45 109 19 14 14 [(0, 14)] far109_6Hard far109_6Cuts 12 14 =
  true := by decide +kernel

theorem far109_6Table : hardAll false 109 0 far109_6Hard = true := by decide +kernel

theorem far109_6Codes : codes false 109 0 far109_6Cuts = true := by decide +kernel

def far109_7Hard : List Nat := []

def far109_7Cuts : Marks := [([], [(7398244, 1107203943, 28), (7489684, 1107206970, 22), (7845189, 1107218580, 1)]),
  ([], [(8065364, 1107225642, 19), (8147826, 1107228264, 14)])]

theorem far109_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 45 109 19 14 14 [(0, 14)] far109_7Hard far109_7Cuts 14 16 =
  true := by decide +kernel

theorem far109_7Table : hardAll false 109 0 far109_7Hard = true := by decide +kernel

theorem far109_7Codes : codes false 109 0 far109_7Cuts = true := by decide +kernel

def far110_0Hard : List Nat := []

def far110_0Cuts : Marks := [([], [(73860, 1107240438, 27), (186606, 1107247378, 20), (211093, 1107248872, 19)]),
  ([], [(614867, 1107272929, 26), (778044, 1107282346, 16)])]

theorem far110_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 46 110 19 14 14 [(0, 14)] far110_0Hard far110_0Cuts 0 2 =
  true := by decide +kernel

theorem far110_0Table : hardAll false 110 0 far110_0Hard = true := by decide +kernel

theorem far110_0Codes : codes false 110 0 far110_0Cuts = true := by decide +kernel

def far110_1Hard : List Nat := []

def far110_1Cuts : Marks := [([], []),
  ([], [])]

theorem far110_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 46 110 19 14 14 [(0, 14)] far110_1Hard far110_1Cuts 2 4 =
  true := by decide +kernel

theorem far110_1Table : hardAll false 110 0 far110_1Hard = true := by decide +kernel

theorem far110_1Codes : codes false 110 0 far110_1Cuts = true := by decide +kernel

def far110_2Hard : List Nat := []

def far110_2Cuts : Marks := [([], []),
  ([], [(2810554, 1107341799, 20)])]

theorem far110_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 46 110 19 14 14 [(0, 14)] far110_2Hard far110_2Cuts 4 6 =
  true := by decide +kernel

theorem far110_2Table : hardAll false 110 0 far110_2Hard = true := by decide +kernel

theorem far110_2Codes : codes false 110 0 far110_2Cuts = true := by decide +kernel

def far110_3Hard : List Nat := []

def far110_3Cuts : Marks := [([], [(3330118, 1107353688, 20)]),
  ([], [])]

theorem far110_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 46 110 19 14 14 [(0, 14)] far110_3Hard far110_3Cuts 6 8 =
  true := by decide +kernel

theorem far110_3Table : hardAll false 110 0 far110_3Hard = true := by decide +kernel

theorem far110_3Codes : codes false 110 0 far110_3Cuts = true := by decide +kernel

def far110_4Hard : List Nat := []

def far110_4Cuts : Marks := [([], [(4524483, 1107379130, 11), (4698996, 1107382649, 1)]),
  ([], [(4824759, 1107385155, 25), (5179293, 1107392096, 3), (5183486, 1107392178, 3)])]

theorem far110_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 46 110 19 14 14 [(0, 14)] far110_4Hard far110_4Cuts 8 10 =
  true := by decide +kernel

theorem far110_4Table : hardAll false 110 0 far110_4Hard = true := by decide +kernel

theorem far110_4Codes : codes false 110 0 far110_4Cuts = true := by decide +kernel

def far110_5Hard : List Nat := []

def far110_5Cuts : Marks := [([], [(5295622, 1107394335, 28)]),
  ([], [])]

theorem far110_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 46 110 19 14 14 [(0, 14)] far110_5Hard far110_5Cuts 10 12 =
  true := by decide +kernel

theorem far110_5Table : hardAll false 110 0 far110_5Hard = true := by decide +kernel

theorem far110_5Codes : codes false 110 0 far110_5Cuts = true := by decide +kernel

def far110_6Hard : List Nat := []

def far110_6Cuts : Marks := [([], []),
  ([], [(7213719, 1107428722, 7), (7237306, 1107429117, 6)])]

theorem far110_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 46 110 19 14 14 [(0, 14)] far110_6Hard far110_6Cuts 12 14 =
  true := by decide +kernel

theorem far110_6Table : hardAll false 110 0 far110_6Hard = true := by decide +kernel

theorem far110_6Codes : codes false 110 0 far110_6Cuts = true := by decide +kernel

def far110_7Hard : List Nat := []

def far110_7Cuts : Marks := [([], []),
  ([], [(8064603, 1107442641, 19), (8282888, 1107446097, 6)])]

theorem far110_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 46 110 19 14 14 [(0, 14)] far110_7Hard far110_7Cuts 14 16 =
  true := by decide +kernel

theorem far110_7Table : hardAll false 110 0 far110_7Hard = true := by decide +kernel

theorem far110_7Codes : codes false 110 0 far110_7Cuts = true := by decide +kernel

def far111_0Hard : List Nat := []

def far111_0Cuts : Marks := [([], []),
  ([], [(544286, 1107464234, 30), (665078, 1107467755, 23)])]

theorem far111_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 47 111 19 14 14 [(0, 14)] far111_0Hard far111_0Cuts 0 2 =
  true := by decide +kernel

theorem far111_0Table : hardAll false 111 0 far111_0Hard = true := by decide +kernel

theorem far111_0Codes : codes false 111 0 far111_0Cuts = true := by decide +kernel

def far111_1Hard : List Nat := []

def far111_1Cuts : Marks := [([], [(1302262, 1107485583, 16)]),
  ([], [(1730058, 1107496907, 22)])]

theorem far111_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 47 111 19 14 14 [(0, 14)] far111_1Hard far111_1Cuts 2 4 =
  true := by decide +kernel

theorem far111_1Table : hardAll false 111 0 far111_1Hard = true := by decide +kernel

theorem far111_1Codes : codes false 111 0 far111_1Cuts = true := by decide +kernel

def far111_2Hard : List Nat := []

def far111_2Cuts : Marks := [([], []),
  ([], [(2767132, 1107522485, 23)])]

theorem far111_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 47 111 19 14 14 [(0, 14)] far111_2Hard far111_2Cuts 4 6 =
  true := by decide +kernel

theorem far111_2Table : hardAll false 111 0 far111_2Hard = true := by decide +kernel

theorem far111_2Codes : codes false 111 0 far111_2Cuts = true := by decide +kernel

def far111_3Hard : List Nat := []

def far111_3Cuts : Marks := [([], []),
  ([], [(3857828, 1107546938, 20), (3926882, 1107548412, 16)])]

theorem far111_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 47 111 19 14 14 [(0, 14)] far111_3Hard far111_3Cuts 6 8 =
  true := by decide +kernel

theorem far111_3Table : hardAll false 111 0 far111_3Hard = true := by decide +kernel

theorem far111_3Codes : codes false 111 0 far111_3Cuts = true := by decide +kernel

def far111_4Hard : List Nat := []

def far111_4Cuts : Marks := [([], []),
  ([], [(5223183, 1107574648, 1)])]

theorem far111_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 47 111 19 14 14 [(0, 14)] far111_4Hard far111_4Cuts 8 10 =
  true := by decide +kernel

theorem far111_4Table : hardAll false 111 0 far111_4Hard = true := by decide +kernel

theorem far111_4Codes : codes false 111 0 far111_4Cuts = true := by decide +kernel

def far111_5Hard : List Nat := []

def far111_5Cuts : Marks := [([], []),
  ([], [(6105933, 1107591120, 11)])]

theorem far111_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 47 111 19 14 14 [(0, 14)] far111_5Hard far111_5Cuts 10 12 =
  true := by decide +kernel

theorem far111_5Table : hardAll false 111 0 far111_5Hard = true := by decide +kernel

theorem far111_5Codes : codes false 111 0 far111_5Cuts = true := by decide +kernel

def far111_6Hard : List Nat := []

def far111_6Cuts : Marks := [([(16, .cols .cell .cell)], []),
  ([], [(7126450, 1107608956, 13)])]

theorem far111_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 47 111 19 14 14 [(0, 13), (0, 14)] far111_6Hard
  far111_6Cuts 12 14 = true := by decide +kernel

theorem far111_6Table : hardAll false 111 0 far111_6Hard = true := by decide +kernel

theorem far111_6Codes : codes false 111 0 far111_6Cuts = true := by decide +kernel

def far111_7Hard : List Nat := []

def far111_7Cuts : Marks := [([], [(7653122, 1107617707, 12)]),
  ([(31, .cols .cell .cell)], [])]

theorem far111_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 0 47 111 19 14 14 [(0, 13), (0, 14)] far111_7Hard
  far111_7Cuts 14 16 = true := by decide +kernel

theorem far111_7Table : hardAll false 111 0 far111_7Hard = true := by decide +kernel

theorem far111_7Codes : codes false 111 0 far111_7Cuts = true := by decide +kernel

def far112_0Hard : List Nat := []

def far112_0Cuts : Marks := [([], []),
  ([], [])]

theorem far112_0Sweep : Plane.sweep ⟨92, 198, 142, 82, 5, 23, 302, byConst⟩ .far 11 5 0 48 112 19 14 14 [(0, 14)] far112_0Hard far112_0Cuts 0 2 = true
  := by decide +kernel

theorem far112_0Table : logAll 112 far112_0Hard = true := by decide +kernel

def far112_1Hard : List Nat := []

def far112_1Cuts : Marks := [([], []),
  ([], [])]

theorem far112_1Sweep : Plane.sweep ⟨92, 198, 142, 82, 5, 23, 302, byConst⟩ .far 11 5 0 48 112 19 14 14 [(0, 14)] far112_1Hard far112_1Cuts 2 4 = true
  := by decide +kernel

theorem far112_1Table : logAll 112 far112_1Hard = true := by decide +kernel

def far112_2Hard : List Nat := []

def far112_2Cuts : Marks := [([], []),
  ([], [])]

theorem far112_2Sweep : Plane.sweep ⟨92, 198, 142, 82, 5, 23, 302, byConst⟩ .far 11 5 0 48 112 19 14 14 [(0, 14)] far112_2Hard far112_2Cuts 4 6 = true
  := by decide +kernel

theorem far112_2Table : logAll 112 far112_2Hard = true := by decide +kernel

def far112_3Hard : List Nat := []

def far112_3Cuts : Marks := [([], []),
  ([], [])]

theorem far112_3Sweep : Plane.sweep ⟨92, 198, 142, 82, 5, 23, 302, byConst⟩ .far 11 5 0 48 112 19 14 14 [(0, 14)] far112_3Hard far112_3Cuts 6 8 = true
  := by decide +kernel

theorem far112_3Table : logAll 112 far112_3Hard = true := by decide +kernel

def far112_4Hard : List Nat := []

def far112_4Cuts : Marks := [([], []),
  ([], [])]

theorem far112_4Sweep : Plane.sweep ⟨92, 198, 142, 82, 5, 23, 302, byConst⟩ .far 11 5 0 48 112 19 14 14 [(0, 14)] far112_4Hard far112_4Cuts 8 10 =
  true := by decide +kernel

theorem far112_4Table : logAll 112 far112_4Hard = true := by decide +kernel

def far112_5Hard : List Nat := []

def far112_5Cuts : Marks := [([], []),
  ([], [])]

theorem far112_5Sweep : Plane.sweep ⟨92, 198, 142, 82, 5, 23, 302, byConst⟩ .far 11 5 0 48 112 19 14 14 [(0, 14)] far112_5Hard far112_5Cuts 10 12 =
  true := by decide +kernel

theorem far112_5Table : logAll 112 far112_5Hard = true := by decide +kernel

def far112_6Hard : List Nat := []

def far112_6Cuts : Marks := [([], []),
  ([], [])]

theorem far112_6Sweep : Plane.sweep ⟨92, 198, 142, 82, 5, 23, 302, byConst⟩ .far 11 5 0 48 112 19 14 14 [(0, 14)] far112_6Hard far112_6Cuts 12 14 =
  true := by decide +kernel

theorem far112_6Table : logAll 112 far112_6Hard = true := by decide +kernel

def far112_7Hard : List Nat := []

def far112_7Cuts : Marks := [([], []),
  ([], [])]

theorem far112_7Sweep : Plane.sweep ⟨92, 198, 142, 82, 5, 23, 302, byConst⟩ .far 11 5 0 48 112 19 14 14 [(0, 14)] far112_7Hard far112_7Cuts 14 16 =
  true := by decide +kernel

theorem far112_7Table : logAll 112 far112_7Hard = true := by decide +kernel

def far113_0Hard : List Nat := []

def far113_0Cuts : Marks := [([], []),
  ([], [])]

theorem far113_0Sweep : Plane.sweep ⟨93, 198, 142, 82, 5, 23, 303, byConst⟩ .far 11 5 0 49 113 19 14 14 [(0, 14)] far113_0Hard far113_0Cuts 0 2 = true
  := by decide +kernel

theorem far113_0Table : logAll 113 far113_0Hard = true := by decide +kernel

def far113_1Hard : List Nat := []

def far113_1Cuts : Marks := [([], []),
  ([], [])]

theorem far113_1Sweep : Plane.sweep ⟨93, 198, 142, 82, 5, 23, 303, byConst⟩ .far 11 5 0 49 113 19 14 14 [(0, 14)] far113_1Hard far113_1Cuts 2 4 = true
  := by decide +kernel

theorem far113_1Table : logAll 113 far113_1Hard = true := by decide +kernel

def far113_2Hard : List Nat := []

def far113_2Cuts : Marks := [([], []),
  ([], [])]

theorem far113_2Sweep : Plane.sweep ⟨93, 198, 142, 82, 5, 23, 303, byConst⟩ .far 11 5 0 49 113 19 14 14 [(0, 14)] far113_2Hard far113_2Cuts 4 6 = true
  := by decide +kernel

theorem far113_2Table : logAll 113 far113_2Hard = true := by decide +kernel

def far113_3Hard : List Nat := []

def far113_3Cuts : Marks := [([], []),
  ([], [])]

theorem far113_3Sweep : Plane.sweep ⟨93, 198, 142, 82, 5, 23, 303, byConst⟩ .far 11 5 0 49 113 19 14 14 [(0, 14)] far113_3Hard far113_3Cuts 6 8 = true
  := by decide +kernel

theorem far113_3Table : logAll 113 far113_3Hard = true := by decide +kernel

def far113_4Hard : List Nat := []

def far113_4Cuts : Marks := [([], []),
  ([], [])]

theorem far113_4Sweep : Plane.sweep ⟨93, 198, 142, 82, 5, 23, 303, byConst⟩ .far 11 5 0 49 113 19 14 14 [(0, 14)] far113_4Hard far113_4Cuts 8 10 =
  true := by decide +kernel

theorem far113_4Table : logAll 113 far113_4Hard = true := by decide +kernel

def far113_5Hard : List Nat := []

def far113_5Cuts : Marks := [([], []),
  ([], [])]

theorem far113_5Sweep : Plane.sweep ⟨93, 198, 142, 82, 5, 23, 303, byConst⟩ .far 11 5 0 49 113 19 14 14 [(0, 14)] far113_5Hard far113_5Cuts 10 12 =
  true := by decide +kernel

theorem far113_5Table : logAll 113 far113_5Hard = true := by decide +kernel

def far113_6Hard : List Nat := []

def far113_6Cuts : Marks := [([], []),
  ([], [])]

theorem far113_6Sweep : Plane.sweep ⟨93, 198, 142, 82, 5, 23, 303, byConst⟩ .far 11 5 0 49 113 19 14 14 [(0, 14)] far113_6Hard far113_6Cuts 12 14 =
  true := by decide +kernel

theorem far113_6Table : logAll 113 far113_6Hard = true := by decide +kernel

def far113_7Hard : List Nat := []

def far113_7Cuts : Marks := [([], []),
  ([], [])]

theorem far113_7Sweep : Plane.sweep ⟨93, 198, 142, 82, 5, 23, 303, byConst⟩ .far 11 5 0 49 113 19 14 14 [(0, 14)] far113_7Hard far113_7Cuts 14 16 =
  true := by decide +kernel

theorem far113_7Table : logAll 113 far113_7Hard = true := by decide +kernel

def far114_0Hard : List Nat := []

def far114_0Cuts : Marks := [([], []),
  ([], [])]

theorem far114_0Sweep : Plane.sweep ⟨94, 198, 142, 82, 5, 23, 304, byConst⟩ .far 11 5 0 50 114 19 14 14 [(0, 14)] far114_0Hard far114_0Cuts 0 2 = true
  := by decide +kernel

theorem far114_0Table : logAll 114 far114_0Hard = true := by decide +kernel

def far114_1Hard : List Nat := []

def far114_1Cuts : Marks := [([], []),
  ([], [])]

theorem far114_1Sweep : Plane.sweep ⟨94, 198, 142, 82, 5, 23, 304, byConst⟩ .far 11 5 0 50 114 19 14 14 [(0, 14)] far114_1Hard far114_1Cuts 2 4 = true
  := by decide +kernel

theorem far114_1Table : logAll 114 far114_1Hard = true := by decide +kernel

def far114_2Hard : List Nat := []

def far114_2Cuts : Marks := [([], []),
  ([], [])]

theorem far114_2Sweep : Plane.sweep ⟨94, 198, 142, 82, 5, 23, 304, byConst⟩ .far 11 5 0 50 114 19 14 14 [(0, 14)] far114_2Hard far114_2Cuts 4 6 = true
  := by decide +kernel

theorem far114_2Table : logAll 114 far114_2Hard = true := by decide +kernel

def far114_3Hard : List Nat := []

def far114_3Cuts : Marks := [([], []),
  ([], [])]

theorem far114_3Sweep : Plane.sweep ⟨94, 198, 142, 82, 5, 23, 304, byConst⟩ .far 11 5 0 50 114 19 14 14 [(0, 14)] far114_3Hard far114_3Cuts 6 8 = true
  := by decide +kernel

theorem far114_3Table : logAll 114 far114_3Hard = true := by decide +kernel

def far114_4Hard : List Nat := []

def far114_4Cuts : Marks := [([], []),
  ([], [])]

theorem far114_4Sweep : Plane.sweep ⟨94, 198, 142, 82, 5, 23, 304, byConst⟩ .far 11 5 0 50 114 19 14 14 [(0, 14)] far114_4Hard far114_4Cuts 8 10 =
  true := by decide +kernel

theorem far114_4Table : logAll 114 far114_4Hard = true := by decide +kernel

def far114_5Hard : List Nat := []

def far114_5Cuts : Marks := [([], []),
  ([], [])]

theorem far114_5Sweep : Plane.sweep ⟨94, 198, 142, 82, 5, 23, 304, byConst⟩ .far 11 5 0 50 114 19 14 14 [(0, 14)] far114_5Hard far114_5Cuts 10 12 =
  true := by decide +kernel

theorem far114_5Table : logAll 114 far114_5Hard = true := by decide +kernel

def far114_6Hard : List Nat := []

def far114_6Cuts : Marks := [([], []),
  ([], [])]

theorem far114_6Sweep : Plane.sweep ⟨94, 198, 142, 82, 5, 23, 304, byConst⟩ .far 11 5 0 50 114 19 14 14 [(0, 14)] far114_6Hard far114_6Cuts 12 14 =
  true := by decide +kernel

theorem far114_6Table : logAll 114 far114_6Hard = true := by decide +kernel

def far114_7Hard : List Nat := []

def far114_7Cuts : Marks := [([], []),
  ([], [])]

theorem far114_7Sweep : Plane.sweep ⟨94, 198, 142, 82, 5, 23, 304, byConst⟩ .far 11 5 0 50 114 19 14 14 [(0, 14)] far114_7Hard far114_7Cuts 14 16 =
  true := by decide +kernel

theorem far114_7Table : logAll 114 far114_7Hard = true := by decide +kernel

def far115_0Hard : List Nat := []

def far115_0Cuts : Marks := [([], []),
  ([], [])]

theorem far115_0Sweep : Plane.sweep ⟨95, 198, 142, 82, 5, 23, 305, byConst⟩ .far 11 5 0 51 115 19 14 14 [(0, 14)] far115_0Hard far115_0Cuts 0 2 = true
  := by decide +kernel

theorem far115_0Table : logAll 115 far115_0Hard = true := by decide +kernel

def far115_1Hard : List Nat := []

def far115_1Cuts : Marks := [([], []),
  ([], [])]

theorem far115_1Sweep : Plane.sweep ⟨95, 198, 142, 82, 5, 23, 305, byConst⟩ .far 11 5 0 51 115 19 14 14 [(0, 14)] far115_1Hard far115_1Cuts 2 4 = true
  := by decide +kernel

theorem far115_1Table : logAll 115 far115_1Hard = true := by decide +kernel

def far115_2Hard : List Nat := []

def far115_2Cuts : Marks := [([], []),
  ([], [])]

theorem far115_2Sweep : Plane.sweep ⟨95, 198, 142, 82, 5, 23, 305, byConst⟩ .far 11 5 0 51 115 19 14 14 [(0, 14)] far115_2Hard far115_2Cuts 4 6 = true
  := by decide +kernel

theorem far115_2Table : logAll 115 far115_2Hard = true := by decide +kernel

def far115_3Hard : List Nat := []

def far115_3Cuts : Marks := [([], []),
  ([], [])]

theorem far115_3Sweep : Plane.sweep ⟨95, 198, 142, 82, 5, 23, 305, byConst⟩ .far 11 5 0 51 115 19 14 14 [(0, 14)] far115_3Hard far115_3Cuts 6 8 = true
  := by decide +kernel

theorem far115_3Table : logAll 115 far115_3Hard = true := by decide +kernel

def far115_4Hard : List Nat := []

def far115_4Cuts : Marks := [([], []),
  ([], [])]

theorem far115_4Sweep : Plane.sweep ⟨95, 198, 142, 82, 5, 23, 305, byConst⟩ .far 11 5 0 51 115 19 14 14 [(0, 14)] far115_4Hard far115_4Cuts 8 10 =
  true := by decide +kernel

theorem far115_4Table : logAll 115 far115_4Hard = true := by decide +kernel

def far115_5Hard : List Nat := []

def far115_5Cuts : Marks := [([], []),
  ([], [])]

theorem far115_5Sweep : Plane.sweep ⟨95, 198, 142, 82, 5, 23, 305, byConst⟩ .far 11 5 0 51 115 19 14 14 [(0, 14)] far115_5Hard far115_5Cuts 10 12 =
  true := by decide +kernel

theorem far115_5Table : logAll 115 far115_5Hard = true := by decide +kernel

def far115_6Hard : List Nat := []

def far115_6Cuts : Marks := [([], []),
  ([], [])]

theorem far115_6Sweep : Plane.sweep ⟨95, 198, 142, 82, 5, 23, 305, byConst⟩ .far 11 5 0 51 115 19 14 14 [(0, 14)] far115_6Hard far115_6Cuts 12 14 =
  true := by decide +kernel

theorem far115_6Table : logAll 115 far115_6Hard = true := by decide +kernel

def far115_7Hard : List Nat := []

def far115_7Cuts : Marks := [([], []),
  ([], [])]

theorem far115_7Sweep : Plane.sweep ⟨95, 198, 142, 82, 5, 23, 305, byConst⟩ .far 11 5 0 51 115 19 14 14 [(0, 14)] far115_7Hard far115_7Cuts 14 16 =
  true := by decide +kernel

theorem far115_7Table : logAll 115 far115_7Hard = true := by decide +kernel

def far116_0Hard : List Nat := []

def far116_0Cuts : Marks := [([(22, .cols .cell .cell)], []),
  ([], [])]

theorem far116_0Sweep : Plane.sweep ⟨96, 198, 142, 82, 5, 23, 306, byConst⟩ .far 11 5 0 52 116 19 14 14 [(0, 13), (0, 14)] far116_0Hard far116_0Cuts 0
  2 = true := by decide +kernel

theorem far116_0Table : logAll 116 far116_0Hard = true := by decide +kernel

def far116_1Hard : List Nat := []

def far116_1Cuts : Marks := [([], []),
  ([], [])]

theorem far116_1Sweep : Plane.sweep ⟨96, 198, 142, 82, 5, 23, 306, byConst⟩ .far 11 5 0 52 116 19 14 14 [(0, 14)] far116_1Hard far116_1Cuts 2 4 = true
  := by decide +kernel

theorem far116_1Table : logAll 116 far116_1Hard = true := by decide +kernel

def far116_2Hard : List Nat := []

def far116_2Cuts : Marks := [([], []),
  ([], [])]

theorem far116_2Sweep : Plane.sweep ⟨96, 198, 142, 82, 5, 23, 306, byConst⟩ .far 11 5 0 52 116 19 14 14 [(0, 14)] far116_2Hard far116_2Cuts 4 6 = true
  := by decide +kernel

theorem far116_2Table : logAll 116 far116_2Hard = true := by decide +kernel

def far116_3Hard : List Nat := []

def far116_3Cuts : Marks := [([], []),
  ([], [])]

theorem far116_3Sweep : Plane.sweep ⟨96, 198, 142, 82, 5, 23, 306, byConst⟩ .far 11 5 0 52 116 19 14 14 [(0, 14)] far116_3Hard far116_3Cuts 6 8 = true
  := by decide +kernel

theorem far116_3Table : logAll 116 far116_3Hard = true := by decide +kernel

def far116_4Hard : List Nat := []

def far116_4Cuts : Marks := [([], []),
  ([], [])]

theorem far116_4Sweep : Plane.sweep ⟨96, 198, 142, 82, 5, 23, 306, byConst⟩ .far 11 5 0 52 116 19 14 14 [(0, 14)] far116_4Hard far116_4Cuts 8 10 =
  true := by decide +kernel

theorem far116_4Table : logAll 116 far116_4Hard = true := by decide +kernel

def far116_5Hard : List Nat := []

def far116_5Cuts : Marks := [([], []),
  ([], [])]

theorem far116_5Sweep : Plane.sweep ⟨96, 198, 142, 82, 5, 23, 306, byConst⟩ .far 11 5 0 52 116 19 14 14 [(0, 14)] far116_5Hard far116_5Cuts 10 12 =
  true := by decide +kernel

theorem far116_5Table : logAll 116 far116_5Hard = true := by decide +kernel

def far116_6Hard : List Nat := []

def far116_6Cuts : Marks := [([], []),
  ([], [])]

theorem far116_6Sweep : Plane.sweep ⟨96, 198, 142, 82, 5, 23, 306, byConst⟩ .far 11 5 0 52 116 19 14 14 [(0, 14)] far116_6Hard far116_6Cuts 12 14 =
  true := by decide +kernel

theorem far116_6Table : logAll 116 far116_6Hard = true := by decide +kernel

def far116_7Hard : List Nat := []

def far116_7Cuts : Marks := [([], []),
  ([], [])]

theorem far116_7Sweep : Plane.sweep ⟨96, 198, 142, 82, 5, 23, 306, byConst⟩ .far 11 5 0 52 116 19 14 14 [(0, 14)] far116_7Hard far116_7Cuts 14 16 =
  true := by decide +kernel

theorem far116_7Table : logAll 116 far116_7Hard = true := by decide +kernel

def far117_0Hard : List Nat := []

def far117_0Cuts : Marks := [([], []),
  ([], [])]

theorem far117_0Sweep : Plane.sweep ⟨97, 198, 142, 82, 5, 23, 307, byConst⟩ .far 11 5 0 53 117 19 14 14 [(0, 14)] far117_0Hard far117_0Cuts 0 2 = true
  := by decide +kernel

theorem far117_0Table : logAll 117 far117_0Hard = true := by decide +kernel

def far117_1Hard : List Nat := []

def far117_1Cuts : Marks := [([], []),
  ([], [])]

theorem far117_1Sweep : Plane.sweep ⟨97, 198, 142, 82, 5, 23, 307, byConst⟩ .far 11 5 0 53 117 19 14 14 [(0, 14)] far117_1Hard far117_1Cuts 2 4 = true
  := by decide +kernel

theorem far117_1Table : logAll 117 far117_1Hard = true := by decide +kernel

def far117_2Hard : List Nat := []

def far117_2Cuts : Marks := [([], []),
  ([], [])]

theorem far117_2Sweep : Plane.sweep ⟨97, 198, 142, 82, 5, 23, 307, byConst⟩ .far 11 5 0 53 117 19 14 14 [(0, 14)] far117_2Hard far117_2Cuts 4 6 = true
  := by decide +kernel

theorem far117_2Table : logAll 117 far117_2Hard = true := by decide +kernel

def far117_3Hard : List Nat := []

def far117_3Cuts : Marks := [([], []),
  ([], [])]

theorem far117_3Sweep : Plane.sweep ⟨97, 198, 142, 82, 5, 23, 307, byConst⟩ .far 11 5 0 53 117 19 14 14 [(0, 14)] far117_3Hard far117_3Cuts 6 8 = true
  := by decide +kernel

theorem far117_3Table : logAll 117 far117_3Hard = true := by decide +kernel

def far117_4Hard : List Nat := []

def far117_4Cuts : Marks := [([], []),
  ([], [])]

theorem far117_4Sweep : Plane.sweep ⟨97, 198, 142, 82, 5, 23, 307, byConst⟩ .far 11 5 0 53 117 19 14 14 [(0, 14)] far117_4Hard far117_4Cuts 8 10 =
  true := by decide +kernel

theorem far117_4Table : logAll 117 far117_4Hard = true := by decide +kernel

def far117_5Hard : List Nat := []

def far117_5Cuts : Marks := [([], []),
  ([], [])]

theorem far117_5Sweep : Plane.sweep ⟨97, 198, 142, 82, 5, 23, 307, byConst⟩ .far 11 5 0 53 117 19 14 14 [(0, 14)] far117_5Hard far117_5Cuts 10 12 =
  true := by decide +kernel

theorem far117_5Table : logAll 117 far117_5Hard = true := by decide +kernel

def far117_6Hard : List Nat := []

def far117_6Cuts : Marks := [([], []),
  ([], [])]

theorem far117_6Sweep : Plane.sweep ⟨97, 198, 142, 82, 5, 23, 307, byConst⟩ .far 11 5 0 53 117 19 14 14 [(0, 14)] far117_6Hard far117_6Cuts 12 14 =
  true := by decide +kernel

theorem far117_6Table : logAll 117 far117_6Hard = true := by decide +kernel

def far117_7Hard : List Nat := []

def far117_7Cuts : Marks := [([], []),
  ([], [])]

theorem far117_7Sweep : Plane.sweep ⟨97, 198, 142, 82, 5, 23, 307, byConst⟩ .far 11 5 0 53 117 19 14 14 [(0, 14)] far117_7Hard far117_7Cuts 14 16 =
  true := by decide +kernel

theorem far117_7Table : logAll 117 far117_7Hard = true := by decide +kernel

def far118_0Hard : List Nat := []

def far118_0Cuts : Marks := [([], []),
  ([(2, .cols .cell .cell)], [])]

theorem far118_0Sweep : Plane.sweep ⟨98, 198, 142, 82, 5, 23, 308, byConst⟩ .far 11 5 0 54 118 19 14 14 [(0, 13), (0, 14)] far118_0Hard far118_0Cuts 0
  2 = true := by decide +kernel

theorem far118_0Table : logAll 118 far118_0Hard = true := by decide +kernel

def far118_1Hard : List Nat := []

def far118_1Cuts : Marks := [([(32, .cols .cell .cell)], []),
  ([], [])]

theorem far118_1Sweep : Plane.sweep ⟨98, 198, 142, 82, 5, 23, 308, byConst⟩ .far 11 5 0 54 118 19 14 14 [(0, 13), (0, 14)] far118_1Hard far118_1Cuts 2
  4 = true := by decide +kernel

theorem far118_1Table : logAll 118 far118_1Hard = true := by decide +kernel

def far118_2Hard : List Nat := []

def far118_2Cuts : Marks := [([], []),
  ([], [])]

theorem far118_2Sweep : Plane.sweep ⟨98, 198, 142, 82, 5, 23, 308, byConst⟩ .far 11 5 0 54 118 19 14 14 [(0, 14)] far118_2Hard far118_2Cuts 4 6 = true
  := by decide +kernel

theorem far118_2Table : logAll 118 far118_2Hard = true := by decide +kernel

def far118_3Hard : List Nat := []

def far118_3Cuts : Marks := [([], []),
  ([], [])]

theorem far118_3Sweep : Plane.sweep ⟨98, 198, 142, 82, 5, 23, 308, byConst⟩ .far 11 5 0 54 118 19 14 14 [(0, 14)] far118_3Hard far118_3Cuts 6 8 = true
  := by decide +kernel

theorem far118_3Table : logAll 118 far118_3Hard = true := by decide +kernel

def far118_4Hard : List Nat := []

def far118_4Cuts : Marks := [([], []),
  ([], [])]

theorem far118_4Sweep : Plane.sweep ⟨98, 198, 142, 82, 5, 23, 308, byConst⟩ .far 11 5 0 54 118 19 14 14 [(0, 14)] far118_4Hard far118_4Cuts 8 10 =
  true := by decide +kernel

theorem far118_4Table : logAll 118 far118_4Hard = true := by decide +kernel

def far118_5Hard : List Nat := []

def far118_5Cuts : Marks := [([], []),
  ([], [])]

theorem far118_5Sweep : Plane.sweep ⟨98, 198, 142, 82, 5, 23, 308, byConst⟩ .far 11 5 0 54 118 19 14 14 [(0, 14)] far118_5Hard far118_5Cuts 10 12 =
  true := by decide +kernel

theorem far118_5Table : logAll 118 far118_5Hard = true := by decide +kernel

def far118_6Hard : List Nat := []

def far118_6Cuts : Marks := [([], []),
  ([], [])]

theorem far118_6Sweep : Plane.sweep ⟨98, 198, 142, 82, 5, 23, 308, byConst⟩ .far 11 5 0 54 118 19 14 14 [(0, 14)] far118_6Hard far118_6Cuts 12 14 =
  true := by decide +kernel

theorem far118_6Table : logAll 118 far118_6Hard = true := by decide +kernel

def far118_7Hard : List Nat := []

def far118_7Cuts : Marks := [([], []),
  ([], [])]

theorem far118_7Sweep : Plane.sweep ⟨98, 198, 142, 82, 5, 23, 308, byConst⟩ .far 11 5 0 54 118 19 14 14 [(0, 14)] far118_7Hard far118_7Cuts 14 16 =
  true := by decide +kernel

theorem far118_7Table : logAll 118 far118_7Hard = true := by decide +kernel

def far119_0Hard : List Nat := []

def far119_0Cuts : Marks := [([(16, .cols .cell .cell)], []),
  ([], [])]

theorem far119_0Sweep : Plane.sweep ⟨99, 198, 142, 82, 5, 23, 309, byConst⟩ .far 11 5 0 55 119 19 14 14 [(0, 13), (0, 14)] far119_0Hard far119_0Cuts 0
  2 = true := by decide +kernel

theorem far119_0Table : logAll 119 far119_0Hard = true := by decide +kernel

def far119_1Hard : List Nat := []

def far119_1Cuts : Marks := [([], []),
  ([], [])]

theorem far119_1Sweep : Plane.sweep ⟨99, 198, 142, 82, 5, 23, 309, byConst⟩ .far 11 5 0 55 119 19 14 14 [(0, 14)] far119_1Hard far119_1Cuts 2 4 = true
  := by decide +kernel

theorem far119_1Table : logAll 119 far119_1Hard = true := by decide +kernel

def far119_2Hard : List Nat := []

def far119_2Cuts : Marks := [([], []),
  ([], [])]

theorem far119_2Sweep : Plane.sweep ⟨99, 198, 142, 82, 5, 23, 309, byConst⟩ .far 11 5 0 55 119 19 14 14 [(0, 14)] far119_2Hard far119_2Cuts 4 6 = true
  := by decide +kernel

theorem far119_2Table : logAll 119 far119_2Hard = true := by decide +kernel

def far119_3Hard : List Nat := []

def far119_3Cuts : Marks := [([], []),
  ([], [])]

theorem far119_3Sweep : Plane.sweep ⟨99, 198, 142, 82, 5, 23, 309, byConst⟩ .far 11 5 0 55 119 19 14 14 [(0, 14)] far119_3Hard far119_3Cuts 6 8 = true
  := by decide +kernel

theorem far119_3Table : logAll 119 far119_3Hard = true := by decide +kernel

def far119_4Hard : List Nat := []

def far119_4Cuts : Marks := [([], []),
  ([], [])]

theorem far119_4Sweep : Plane.sweep ⟨99, 198, 142, 82, 5, 23, 309, byConst⟩ .far 11 5 0 55 119 19 14 14 [(0, 14)] far119_4Hard far119_4Cuts 8 10 =
  true := by decide +kernel

theorem far119_4Table : logAll 119 far119_4Hard = true := by decide +kernel

def far119_5Hard : List Nat := []

def far119_5Cuts : Marks := [([], []),
  ([], [])]

theorem far119_5Sweep : Plane.sweep ⟨99, 198, 142, 82, 5, 23, 309, byConst⟩ .far 11 5 0 55 119 19 14 14 [(0, 14)] far119_5Hard far119_5Cuts 10 12 =
  true := by decide +kernel

theorem far119_5Table : logAll 119 far119_5Hard = true := by decide +kernel

def far119_6Hard : List Nat := []

def far119_6Cuts : Marks := [([], []),
  ([], [])]

theorem far119_6Sweep : Plane.sweep ⟨99, 198, 142, 82, 5, 23, 309, byConst⟩ .far 11 5 0 55 119 19 14 14 [(0, 14)] far119_6Hard far119_6Cuts 12 14 =
  true := by decide +kernel

theorem far119_6Table : logAll 119 far119_6Hard = true := by decide +kernel

def far119_7Hard : List Nat := []

def far119_7Cuts : Marks := [([(3, .cols .cell .cell)], []),
  ([], [])]

theorem far119_7Sweep : Plane.sweep ⟨99, 198, 142, 82, 5, 23, 309, byConst⟩ .far 11 5 0 55 119 19 14 14 [(0, 13), (0, 14)] far119_7Hard far119_7Cuts
  14 16 = true := by decide +kernel

theorem far119_7Table : logAll 119 far119_7Hard = true := by decide +kernel

def far120_0Hard : List Nat := []

def far120_0Cuts : Marks := [([(32, .cols .cell .cell)], []),
  ([], [])]

theorem far120_0Sweep : Plane.sweep ⟨100, 198, 142, 82, 5, 23, 310, byConst⟩ .far 11 5 0 56 120 19 14 14 [(0, 13), (0, 14)] far120_0Hard far120_0Cuts
  0 2 = true := by decide +kernel

theorem far120_0Table : logAll 120 far120_0Hard = true := by decide +kernel

def far120_1Hard : List Nat := [1630563]

def far120_1Cuts : Marks := [([], []),
  ([], [])]

theorem far120_1Sweep : Plane.sweep ⟨100, 198, 142, 82, 5, 23, 310, byConst⟩ .far 11 5 0 56 120 19 14 14 [(0, 14)] far120_1Hard far120_1Cuts 2 4 =
  true := by decide +kernel

theorem far120_1Table : logAll 120 far120_1Hard = true := by decide +kernel

def far120_2Hard : List Nat := []

def far120_2Cuts : Marks := [([], []),
  ([], [])]

theorem far120_2Sweep : Plane.sweep ⟨100, 198, 142, 82, 5, 23, 310, byConst⟩ .far 11 5 0 56 120 19 14 14 [(0, 14)] far120_2Hard far120_2Cuts 4 6 =
  true := by decide +kernel

theorem far120_2Table : logAll 120 far120_2Hard = true := by decide +kernel

def far120_3Hard : List Nat := []

def far120_3Cuts : Marks := [([], []),
  ([], [])]

theorem far120_3Sweep : Plane.sweep ⟨100, 198, 142, 82, 5, 23, 310, byConst⟩ .far 11 5 0 56 120 19 14 14 [(0, 14)] far120_3Hard far120_3Cuts 6 8 =
  true := by decide +kernel

theorem far120_3Table : logAll 120 far120_3Hard = true := by decide +kernel

def far120_4Hard : List Nat := []

def far120_4Cuts : Marks := [([], []),
  ([], [])]

theorem far120_4Sweep : Plane.sweep ⟨100, 198, 142, 82, 5, 23, 310, byConst⟩ .far 11 5 0 56 120 19 14 14 [(0, 14)] far120_4Hard far120_4Cuts 8 10 =
  true := by decide +kernel

theorem far120_4Table : logAll 120 far120_4Hard = true := by decide +kernel

def far120_5Hard : List Nat := []

def far120_5Cuts : Marks := [([], []),
  ([], [])]

theorem far120_5Sweep : Plane.sweep ⟨100, 198, 142, 82, 5, 23, 310, byConst⟩ .far 11 5 0 56 120 19 14 14 [(0, 14)] far120_5Hard far120_5Cuts 10 12 =
  true := by decide +kernel

theorem far120_5Table : logAll 120 far120_5Hard = true := by decide +kernel

def far120_6Hard : List Nat := []

def far120_6Cuts : Marks := [([], []),
  ([(25, .cols .cell .cell)], [])]

theorem far120_6Sweep : Plane.sweep ⟨100, 198, 142, 82, 5, 23, 310, byConst⟩ .far 11 5 0 56 120 19 14 14 [(0, 13), (0, 14)] far120_6Hard far120_6Cuts
  12 14 = true := by decide +kernel

theorem far120_6Table : logAll 120 far120_6Hard = true := by decide +kernel

def far120_7Hard : List Nat := []

def far120_7Cuts : Marks := [([], []),
  ([(26, .cols .cell .cell)], [])]

theorem far120_7Sweep : Plane.sweep ⟨100, 198, 142, 82, 5, 23, 310, byConst⟩ .far 11 5 0 56 120 19 14 14 [(0, 13), (0, 14)] far120_7Hard far120_7Cuts
  14 16 = true := by decide +kernel

theorem far120_7Table : logAll 120 far120_7Hard = true := by decide +kernel

def far121_0Hard : List Nat := []

def far121_0Cuts : Marks := [([], []),
  ([], [])]

theorem far121_0Sweep : Plane.sweep ⟨101, 198, 142, 82, 5, 23, 311, byConst⟩ .far 11 5 0 57 121 19 14 14 [(0, 14)] far121_0Hard far121_0Cuts 0 2 =
  true := by decide +kernel

theorem far121_0Table : logAll 121 far121_0Hard = true := by decide +kernel

def far121_1Hard : List Nat := []

def far121_1Cuts : Marks := [([], []),
  ([], [])]

theorem far121_1Sweep : Plane.sweep ⟨101, 198, 142, 82, 5, 23, 311, byConst⟩ .far 11 5 0 57 121 19 14 14 [(0, 14)] far121_1Hard far121_1Cuts 2 4 =
  true := by decide +kernel

theorem far121_1Table : logAll 121 far121_1Hard = true := by decide +kernel

def far121_2Hard : List Nat := []

def far121_2Cuts : Marks := [([], []),
  ([], [])]

theorem far121_2Sweep : Plane.sweep ⟨101, 198, 142, 82, 5, 23, 311, byConst⟩ .far 11 5 0 57 121 19 14 14 [(0, 14)] far121_2Hard far121_2Cuts 4 6 =
  true := by decide +kernel

theorem far121_2Table : logAll 121 far121_2Hard = true := by decide +kernel

def far121_3Hard : List Nat := []

def far121_3Cuts : Marks := [([], []),
  ([], [])]

theorem far121_3Sweep : Plane.sweep ⟨101, 198, 142, 82, 5, 23, 311, byConst⟩ .far 11 5 0 57 121 19 14 14 [(0, 14)] far121_3Hard far121_3Cuts 6 8 =
  true := by decide +kernel

theorem far121_3Table : logAll 121 far121_3Hard = true := by decide +kernel

def far121_4Hard : List Nat := []

def far121_4Cuts : Marks := [([], []),
  ([], [])]

theorem far121_4Sweep : Plane.sweep ⟨101, 198, 142, 82, 5, 23, 311, byConst⟩ .far 11 5 0 57 121 19 14 14 [(0, 14)] far121_4Hard far121_4Cuts 8 10 =
  true := by decide +kernel

theorem far121_4Table : logAll 121 far121_4Hard = true := by decide +kernel

def far121_5Hard : List Nat := []

def far121_5Cuts : Marks := [([], []),
  ([], [])]

theorem far121_5Sweep : Plane.sweep ⟨101, 198, 142, 82, 5, 23, 311, byConst⟩ .far 11 5 0 57 121 19 14 14 [(0, 14)] far121_5Hard far121_5Cuts 10 12 =
  true := by decide +kernel

theorem far121_5Table : logAll 121 far121_5Hard = true := by decide +kernel

def far121_6Hard : List Nat := []

def far121_6Cuts : Marks := [([], []),
  ([], [])]

theorem far121_6Sweep : Plane.sweep ⟨101, 198, 142, 82, 5, 23, 311, byConst⟩ .far 11 5 0 57 121 19 14 14 [(0, 14)] far121_6Hard far121_6Cuts 12 14 =
  true := by decide +kernel

theorem far121_6Table : logAll 121 far121_6Hard = true := by decide +kernel

def far121_7Hard : List Nat := []

def far121_7Cuts : Marks := [([], []),
  ([], [])]

theorem far121_7Sweep : Plane.sweep ⟨101, 198, 142, 82, 5, 23, 311, byConst⟩ .far 11 5 0 57 121 19 14 14 [(0, 14)] far121_7Hard far121_7Cuts 14 16 =
  true := by decide +kernel

theorem far121_7Table : logAll 121 far121_7Hard = true := by decide +kernel

def far122_0Hard : List Nat := []

def far122_0Cuts : Marks := [([], []),
  ([], [])]

theorem far122_0Sweep : Plane.sweep ⟨102, 198, 142, 82, 5, 23, 312, byConst⟩ .far 11 5 0 58 122 19 14 14 [(0, 14)] far122_0Hard far122_0Cuts 0 2 =
  true := by decide +kernel

theorem far122_0Table : logAll 122 far122_0Hard = true := by decide +kernel

def far122_1Hard : List Nat := []

def far122_1Cuts : Marks := [([], []),
  ([], [])]

theorem far122_1Sweep : Plane.sweep ⟨102, 198, 142, 82, 5, 23, 312, byConst⟩ .far 11 5 0 58 122 19 14 14 [(0, 14)] far122_1Hard far122_1Cuts 2 4 =
  true := by decide +kernel

theorem far122_1Table : logAll 122 far122_1Hard = true := by decide +kernel

def far122_2Hard : List Nat := []

def far122_2Cuts : Marks := [([], []),
  ([], [])]

theorem far122_2Sweep : Plane.sweep ⟨102, 198, 142, 82, 5, 23, 312, byConst⟩ .far 11 5 0 58 122 19 14 14 [(0, 14)] far122_2Hard far122_2Cuts 4 6 =
  true := by decide +kernel

theorem far122_2Table : logAll 122 far122_2Hard = true := by decide +kernel

def far122_3Hard : List Nat := []

def far122_3Cuts : Marks := [([], []),
  ([], [])]

theorem far122_3Sweep : Plane.sweep ⟨102, 198, 142, 82, 5, 23, 312, byConst⟩ .far 11 5 0 58 122 19 14 14 [(0, 14)] far122_3Hard far122_3Cuts 6 8 =
  true := by decide +kernel

theorem far122_3Table : logAll 122 far122_3Hard = true := by decide +kernel

def far122_4Hard : List Nat := []

def far122_4Cuts : Marks := [([], []),
  ([], [])]

theorem far122_4Sweep : Plane.sweep ⟨102, 198, 142, 82, 5, 23, 312, byConst⟩ .far 11 5 0 58 122 19 14 14 [(0, 14)] far122_4Hard far122_4Cuts 8 10 =
  true := by decide +kernel

theorem far122_4Table : logAll 122 far122_4Hard = true := by decide +kernel

def far122_5Hard : List Nat := []

def far122_5Cuts : Marks := [([], []),
  ([], [])]

theorem far122_5Sweep : Plane.sweep ⟨102, 198, 142, 82, 5, 23, 312, byConst⟩ .far 11 5 0 58 122 19 14 14 [(0, 14)] far122_5Hard far122_5Cuts 10 12 =
  true := by decide +kernel

theorem far122_5Table : logAll 122 far122_5Hard = true := by decide +kernel

def far122_6Hard : List Nat := []

def far122_6Cuts : Marks := [([], []),
  ([], [])]

theorem far122_6Sweep : Plane.sweep ⟨102, 198, 142, 82, 5, 23, 312, byConst⟩ .far 11 5 0 58 122 19 14 14 [(0, 14)] far122_6Hard far122_6Cuts 12 14 =
  true := by decide +kernel

theorem far122_6Table : logAll 122 far122_6Hard = true := by decide +kernel

end AsIf.Digamma
