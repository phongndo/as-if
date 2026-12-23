import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from 2^-22 to 2^33, part 25, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def right94_0Cuts : Marks := [([(32, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(121114, 813456196, 24), (159760, 813381427, 22), (358732, 813006936, 10)]),
  ([], [(679918, 812437095, 22), (705243, 812393875, 20), (736021, 812341673, 19), (997775, 811911553, 3)]),
  ([], [(1431286, 811249635, 8)]),
  ([], [(1583280, 811031185, 31), (1909175, 810584535, 11)]),
  ([], [(2465954, 809883506, 9)]),
  ([], [(2799541, 809496917, 21), (2894684, 809390848, 15)]),
  ([], []),
  ([], [])]

theorem right94_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 94) (unitS 94) (2^23) 19 14 14 [(0, 11), (0,
  12), (0, 13), (0, 14)] [2395690] right94_0Cuts 0 8 = true :=
  by decide +kernel

theorem right94_0Table : hardAll false 94 (0) [2395690] = true :=
  by decide +kernel

theorem right94_0Codes0 : codesOn false 94 (0) 0 13 right94_0Cuts = true :=
  by decide +kernel

theorem right94_0Codes : codes false 94 (0) right94_0Cuts = true :=
  codes_all (n := 13) right94_0Codes0 (by decide +kernel)

def right94_1Cuts : Marks := [([], [(4432354, 807894900, 17)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(6693991, 806248876, 7)]),
  ([], []),
  ([], []),
  ([(1, .cols .cell .cell)], [(7893003, 805561714, 30), (7986162, 805512536, 24)])]

theorem right94_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 94) (unitS 94) (2^23) 19 14 14 [(0, 13), (0,
  14)] [] right94_1Cuts 8 16 = true :=
  by decide +kernel

theorem right94_1Table : hardAll false 94 (0) [] = true :=
  by decide +kernel

theorem right94_1Codes0 : codesOn false 94 (0) 0 4 right94_1Cuts = true :=
  by decide +kernel

theorem right94_1Codes : codes false 94 (0) right94_1Cuts = true :=
  codes_all (n := 4) right94_1Codes0 (by decide +kernel)

def right95_0Cuts : Marks := [([(32, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(25823, 805254881, 30), (209741, 804897118, 19)]),
  ([], [(648479, 804102477, 24), (828574, 803798189, 13)]),
  ([], [(1165197, 803260192, 24)]),
  ([], [(1705644, 802471492, 23)]),
  ([], [(2241373, 801768827, 23), (2306318, 801688428, 19), (2518316, 801432651, 6)]),
  ([], []),
  ([], [(3155635, 800720292, 31), (3535777, 800331646, 8)]),
  ([], [])]

theorem right95_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 95) (unitS 95) (2^23) 19 14 14 [(0, 11), (0,
  12), (0, 13), (0, 14)] [] right95_0Cuts 0 8 = true :=
  by decide +kernel

theorem right95_0Table : hardAll false 95 (0) [] = true :=
  by decide +kernel

theorem right95_0Codes0 : codesOn false 95 (0) 0 11 right95_0Cuts = true :=
  by decide +kernel

theorem right95_0Codes : codes false 95 (0) right95_0Cuts = true :=
  codes_all (n := 11) right95_0Codes0 (by decide +kernel)

def right95_1Cuts : Marks := [([], []),
  ([], []),
  ([], [(5386415, 798746012, 23), (5485299, 798673194, 17)]),
  ([], []),
  ([], [(6379746, 798058818, 26)]),
  ([], []),
  ([], [(7744227, 797252820, 7)]),
  ([(1, .cols .cell (.cols .cell .cell))], [(8259902, 796982611, 7)])]

theorem right95_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 95) (unitS 95) (2^23) 19 14 14 [(0, 12), (0,
  13), (0, 14)] [] right95_1Cuts 8 16 = true :=
  by decide +kernel

theorem right95_1Table : hardAll false 95 (0) [] = true :=
  by decide +kernel

theorem right95_1Codes0 : codesOn false 95 (0) 0 5 right95_1Cuts = true :=
  by decide +kernel

theorem right95_1Codes : codes false 95 (0) right95_1Cuts = true :=
  codes_all (n := 5) right95_1Codes0 (by decide +kernel)

def right96_0Cuts : Marks := [([(32, .cols (.cols .cell .cell) .cell)], [(101028, 796718108, 25), (267889, 796398563, 15)]),
  ([], [(565356, 795858441, 29)]),
  ([], [(1284171, 794690394, 17)]),
  ([], []),
  ([], []),
  ([], [(2860299, 792651758, 17)]),
  ([], []),
  ([], [(3917704, 791576748, 16)])]

theorem right96_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 96) (unitS 96) (2^23) 19 14 14 [(0, 12), (0,
  13), (0, 14)] [] right96_0Cuts 0 8 = true :=
  by decide +kernel

theorem right96_0Table : hardAll false 96 (0) [] = true :=
  by decide +kernel

theorem right96_0Codes0 : codesOn false 96 (0) 0 6 right96_0Cuts = true :=
  by decide +kernel

theorem right96_0Codes : codes false 96 (0) right96_0Cuts = true :=
  codes_all (n := 6) right96_0Codes0 (by decide +kernel)

end AsIf.Trigamma
