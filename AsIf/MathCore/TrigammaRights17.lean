import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from 2^-22 to 2^33, part 17, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def right75_1Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [(5783676, 966233220, 30), (5990495, 966090346, 18)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem right75_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 75) (unitS 75) (2^23) 19 14 14 [(0, 14)] []
  right75_1Cuts 8 16 = true :=
  by decide +kernel

theorem right75_1Table : hardAll false 75 (0) [] = true :=
  by decide +kernel

theorem right75_1Codes0 : codesOn false 75 (0) 0 2 right75_1Cuts = true :=
  by decide +kernel

theorem right75_1Codes : codes false 75 (0) right75_1Cuts = true :=
  codes_all (n := 2) right75_1Codes0 (by decide +kernel)

def right76_0Cuts : Marks := [([], [(69211, 964554646, 27), (397739, 963932319, 7), (456714, 963825497, 4)]),
  ([], [(548220, 963662545, 30)]),
  ([(10, .cols .cell .cell)], []),
  ([], []),
  ([], [(2376864, 960986992, 14), (2411992, 960944465, 12)]),
  ([], [(2667055, 960643783, 29), (2959658, 960315497, 11)]),
  ([], [(3421896, 959830035, 15), (3455304, 959796418, 13)]),
  ([], [])]

theorem right76_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 76) (unitS 76) (2^23) 19 14 14 [(0, 13), (0,
  14)] [] right76_0Cuts 0 8 = true :=
  by decide +kernel

theorem right76_0Table : hardAll false 76 (0) [] = true :=
  by decide +kernel

theorem right76_0Codes0 : codesOn false 76 (0) 0 10 right76_0Cuts = true :=
  by decide +kernel

theorem right76_0Codes : codes false 76 (0) right76_0Cuts = true :=
  codes_all (n := 10) right76_0Codes0 (by decide +kernel)

def right76_1Cuts : Marks := [([], [(4313910, 958993092, 24)]),
  ([], []),
  ([], [(5324986, 958176096, 26)]),
  ([(4, .cols .cell .cell)], []),
  ([], [(6369820, 957449442, 27)]),
  ([], [(7241974, 956917277, 5)]),
  ([], [(7770415, 956622785, 5)]),
  ([], [(8313942, 956339328, 4)])]

theorem right76_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 76) (unitS 76) (2^23) 19 14 14 [(0, 13), (0,
  14)] [] right76_1Cuts 8 16 = true :=
  by decide +kernel

theorem right76_1Table : hardAll false 76 (0) [] = true :=
  by decide +kernel

theorem right76_1Codes0 : codesOn false 76 (0) 0 6 right76_1Cuts = true :=
  by decide +kernel

theorem right76_1Codes : codes false 76 (0) right76_1Cuts = true :=
  codes_all (n := 6) right76_1Codes0 (by decide +kernel)

def right77_0Cuts : Marks := [([], [(3038, 956296261, 31), (331745, 955664010, 11), (332221, 955663129, 11)]),
  ([], []),
  ([], [(1461126, 953813294, 6)]),
  ([], [(1682907, 953498622, 25), (2056341, 952998971, 2)]),
  ([], [(2243642, 952761582, 23), (2272141, 952726194, 21), (2458084, 952499861, 9)]),
  ([], [(3109512, 951764684, 2)]),
  ([], []),
  ([], [])]

theorem right77_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 77) (unitS 77) (2^23) 19 14 14 [(0, 14)] []
  right77_0Cuts 0 8 = true :=
  by decide +kernel

theorem right77_0Table : hardAll false 77 (0) [] = true :=
  by decide +kernel

theorem right77_0Codes0 : codesOn false 77 (0) 0 10 right77_0Cuts = true :=
  by decide +kernel

theorem right77_0Codes : codes false 77 (0) right77_0Cuts = true :=
  codes_all (n := 10) right77_0Codes0 (by decide +kernel)

def right77_1Cuts : Marks := [([], [(4341623, 950579916, 23), (4423648, 950509134, 18)]),
  ([], []),
  ([], []),
  ([], [(6126775, 949220186, 10)]),
  ([], [(6400045, 949041012, 25)]),
  ([], [(7006361, 948666184, 20)]),
  ([], []),
  ([], [(8277767, 947968752, 6)])]

theorem right77_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 77) (unitS 77) (2^23) 19 14 14 [(0, 14)] []
  right77_1Cuts 8 16 = true :=
  by decide +kernel

theorem right77_1Table : hardAll false 77 (0) [] = true :=
  by decide +kernel

theorem right77_1Codes0 : codesOn false 77 (0) 0 6 right77_1Cuts = true :=
  by decide +kernel

theorem right77_1Codes : codes false 77 (0) right77_1Cuts = true :=
  codes_all (n := 6) right77_1Codes0 (by decide +kernel)

end AsIf.Trigamma
