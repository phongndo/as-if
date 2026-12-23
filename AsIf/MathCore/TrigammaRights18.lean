import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from 2^-22 to 2^33, part 18, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def right78_0Cuts : Marks := [([], [(2769, 947907679, 31), (42358, 947828920, 29), (140566, 947636700, 23)]),
  ([], [(664638, 946681455, 23), (784600, 946478148, 16), (999761, 946126518, 2)]),
  ([], [(1051273, 946044713, 31), (1308760, 945648828, 16), (1325795, 945623377, 15), (1344355, 945595749, 13)]),
  ([], [(1867052, 944858739, 14), (2006861, 944674171, 5)]),
  ([], [(2173241, 944460891, 27), (2376539, 944209237, 14)]),
  ([], [(2784001, 943732430, 22)]),
  ([], []),
  ([], [(3762614, 942717899, 26), (4189783, 942324546, 0)])]

theorem right78_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 78) (unitS 78) (2^23) 19 14 14 [(0, 14)] []
  right78_0Cuts 0 8 = true :=
  by decide +kernel

theorem right78_0Table : hardAll false 78 (0) [] = true :=
  by decide +kernel

theorem right78_0Codes0 : codesOn false 78 (0) 0 17 right78_0Cuts = true :=
  by decide +kernel

theorem right78_0Codes : codes false 78 (0) right78_0Cuts = true :=
  codes_all (n := 17) right78_0Codes0 (by decide +kernel)

def right78_1Cuts : Marks := [([], [(4231339, 942287701, 29)]),
  ([], []),
  ([], [(5538442, 941241007, 13)]),
  ([], []),
  ([], [(6358656, 940678949, 27)]),
  ([], [(7047128, 940253280, 17), (7315810, 940097283, 1)]),
  ([], []),
  ([], [(8308583, 939564429, 4)])]

theorem right78_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 78) (unitS 78) (2^23) 19 14 14 [(0, 14)] []
  right78_1Cuts 8 16 = true :=
  by decide +kernel

theorem right78_1Table : hardAll false 78 (0) [] = true :=
  by decide +kernel

theorem right78_1Codes0 : codesOn false 78 (0) 0 6 right78_1Cuts = true :=
  by decide +kernel

theorem right78_1Codes : codes false 78 (0) right78_1Cuts = true :=
  codes_all (n := 6) right78_1Codes0 (by decide +kernel)

def right79_0Cuts : Marks := [([], [(135178, 939258276, 23)]),
  ([], []),
  ([], []),
  ([], [(1787382, 936577403, 18), (2017015, 936272185, 4)]),
  ([], [(2411372, 935778308, 12)]),
  ([], [(3091853, 935005887, 3)]),
  ([], [(3580312, 934505584, 5), (3624568, 934462265, 2)]),
  ([], [])]

theorem right79_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 79) (unitS 79) (2^23) 19 14 14 [(0, 14)] []
  right79_0Cuts 0 8 = true :=
  by decide +kernel

theorem right79_0Table : hardAll false 79 (0) [] = true :=
  by decide +kernel

theorem right79_0Codes0 : codesOn false 79 (0) 0 7 right79_0Cuts = true :=
  by decide +kernel

theorem right79_0Codes : codes false 79 (0) right79_0Cuts = true :=
  codes_all (n := 7) right79_0Codes0 (by decide +kernel)

def right79_1Cuts : Marks := [([], [(4506783, 933660771, 12), (4544668, 933628800, 10)]),
  ([(28, .cols .cell .cell)], [(5092624, 933186492, 9)]),
  ([], []),
  ([], [(5883218, 932608180, 24)]),
  ([], [(6771115, 932030604, 2)]),
  ([], []),
  ([], [(7683998, 931503308, 11)]),
  ([(1, .cell)], [(7921466, 931375817, 28), (8248800, 931206044, 8), (8293386, 931183436, 5)])]

theorem right79_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 79) (unitS 79) (2^23) 19 14 14 [(0, 13), (0,
  14)] [] right79_1Cuts 8 16 = true :=
  by decide +kernel

theorem right79_1Table : hardAll false 79 (0) [] = true :=
  by decide +kernel

theorem right79_1Codes0 : codesOn false 79 (0) 0 9 right79_1Cuts = true :=
  by decide +kernel

theorem right79_1Codes : codes false 79 (0) right79_1Cuts = true :=
  codes_all (n := 9) right79_1Codes0 (by decide +kernel)

def right80_0Cuts : Marks := [([(32, .cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell) .cell) .cell) .cell) .cell) .cell)], [(380611,
  930407423, 8)]),
  ([], []),
  ([], [(1095367, 929197876, 29), (1213701, 929015000, 21), (1439415, 928678385, 8)]),
  ([], [(1840971, 928116255, 15), (1976756, 927936025, 7)]),
  ([], [(2150873, 927711713, 28)]),
  ([], [(3005756, 926709841, 8)]),
  ([(4, .cols .cell .cell)], [(3499625, 926196722, 10)]),
  ([], [(3973652, 925742777, 13)])]

theorem right80_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 80) (unitS 80) (2^23) 19 14 14 [(0, 5), (0,
  6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [] right80_0Cuts 0 8 = true :=
  by decide +kernel

theorem right80_0Table : hardAll false 80 (0) [] = true :=
  by decide +kernel

theorem right80_0Codes0 : codesOn false 80 (0) 0 10 right80_0Cuts = true :=
  by decide +kernel

theorem right80_0Codes : codes false 80 (0) right80_0Cuts = true :=
  codes_all (n := 10) right80_0Codes0 (by decide +kernel)

end AsIf.Trigamma
