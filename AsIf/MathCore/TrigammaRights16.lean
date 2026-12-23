import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from 2^-22 to 2^33, part 16, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def right73_0Cuts : Marks := [([], [(15236, 989841662, 31)]),
  ([], [(842387, 988338254, 12), (880586, 988275312, 10), (935372, 988185940, 6)]),
  ([], [(1282042, 987643916, 17)]),
  ([], [(1679393, 987068600, 25), (1710265, 987025799, 23)]),
  ([], []),
  ([], [(2698830, 985781330, 27)]),
  ([], []),
  ([(11, .cols .cell .cell)], [(4112833, 984343610, 4)])]

theorem right73_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 73) (unitS 73) (2^23) 19 14 14 [(0, 13), (0,
  14)] [] right73_0Cuts 0 8 = true :=
  by decide +kernel

theorem right73_0Table : hardAll false 73 (0) [] = true :=
  by decide +kernel

theorem right73_0Codes0 : codesOn false 73 (0) 0 9 right73_0Cuts = true :=
  by decide +kernel

theorem right73_0Codes : codes false 73 (0) right73_0Cuts = true :=
  codes_all (n := 9) right73_0Codes0 (by decide +kernel)

def right73_1Cuts : Marks := [([], []),
  ([], [(4917948, 983661595, 19), (5140150, 983487669, 6), (5172825, 983462574, 4)]),
  ([], [(5279718, 983381316, 29)]),
  ([], [(5838240, 982976613, 27), (5898487, 982934850, 23)]),
  ([], [(6525427, 982520293, 17)]),
  ([], []),
  ([], []),
  ([], [])]

theorem right73_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 73) (unitS 73) (2^23) 19 14 14 [(0, 14)] []
  right73_1Cuts 8 16 = true :=
  by decide +kernel

theorem right73_1Table : hardAll false 73 (0) [] = true :=
  by decide +kernel

theorem right73_1Codes0 : codesOn false 73 (0) 0 7 right73_1Cuts = true :=
  by decide +kernel

theorem right73_1Codes : codes false 73 (0) right73_1Cuts = true :=
  codes_all (n := 7) right73_1Codes0 (by decide +kernel)

def right74_0Cuts : Marks := [([], [(11143, 981453053, 31), (230354, 981026504, 17), (355629, 980792347, 10), (404904, 980702073, 7), (422120, 980670771, 6)]),
  ([], []),
  ([], [(1217851, 979346466, 21), (1426989, 979034054, 8), (1428232, 979032236, 8)]),
  ([], [(1698678, 978647554, 24)]),
  ([], [(2139925, 978062368, 29)]),
  ([], []),
  ([], [(3376257, 976656611, 17)]),
  ([], [])]

theorem right74_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 74) (unitS 74) (2^23) 19 14 14 [(0, 14)] []
  right74_0Cuts 0 8 = true :=
  by decide +kernel

theorem right74_0Table : hardAll false 74 (0) [] = true :=
  by decide +kernel

theorem right74_0Codes0 : codesOn false 74 (0) 0 11 right74_0Cuts = true :=
  by decide +kernel

theorem right74_0Codes : codes false 74 (0) right74_0Cuts = true :=
  codes_all (n := 11) right74_0Codes0 (by decide +kernel)

def right74_1Cuts : Marks := [([], [(4538756, 975580160, 10), (4626007, 975507127, 5)]),
  ([], [(5240289, 975019427, 0)]),
  ([], [(5245711, 975015319, 31), (5585794, 974763965, 11)]),
  ([], [(6065780, 974429341, 13)]),
  ([], []),
  ([], [(6818947, 973946859, 31), (6966833, 973857683, 22), (7133028, 973759494, 12), (7315876, 973653870, 1)]),
  ([], [(7513993, 973542167, 21), (7858854, 973354225, 0)]),
  ([], [(8155135, 973199018, 14)])]

theorem right74_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 74) (unitS 74) (2^23) 19 14 14 [(0, 14)] []
  right74_1Cuts 8 16 = true :=
  by decide +kernel

theorem right74_1Table : hardAll false 74 (0) [] = true :=
  by decide +kernel

theorem right74_1Codes0 : codesOn false 74 (0) 0 13 right74_1Cuts = true :=
  by decide +kernel

theorem right74_1Codes : codes false 74 (0) right74_1Cuts = true :=
  codes_all (n := 13) right74_1Codes0 (by decide +kernel)

def right75_0Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [(1656921, 970314131, 26), (1659849, 970310047, 26)]),
  ([], [(2412290, 969333948, 12)]),
  ([], [(3082190, 968572701, 3)]),
  ([], [(3401329, 968240471, 16)]),
  ([], [(3750603, 967896896, 27)])]

theorem right75_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 75) (unitS 75) (2^23) 19 14 14 [(0, 14)] []
  right75_0Cuts 0 8 = true :=
  by decide +kernel

theorem right75_0Table : hardAll false 75 (0) [] = true :=
  by decide +kernel

theorem right75_0Codes0 : codesOn false 75 (0) 0 6 right75_0Cuts = true :=
  by decide +kernel

theorem right75_0Codes : codes false 75 (0) right75_0Cuts = true :=
  codes_all (n := 6) right75_0Codes0 (by decide +kernel)

end AsIf.Trigamma
