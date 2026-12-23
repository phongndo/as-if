import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from 2^-22 to 2^33, part 19, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def right80_1Cuts : Marks := [([], []),
  ([], []),
  ([], [(5274159, 924659124, 30)]),
  ([], []),
  ([], [(6423419, 923859882, 23), (6698600, 923686577, 7)]),
  ([], []),
  ([], []),
  ([], [])]

theorem right80_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 80) (unitS 80) (2^23) 19 14 14 [(0, 14)] []
  right80_1Cuts 8 16 = true :=
  by decide +kernel

theorem right80_1Table : hardAll false 80 (0) [] = true :=
  by decide +kernel

theorem right80_1Codes0 : codesOn false 80 (0) 0 3 right80_1Cuts = true :=
  by decide +kernel

theorem right80_1Codes : codes false 80 (0) right80_1Cuts = true :=
  codes_all (n := 3) right80_1Codes0 (by decide +kernel)

def right81_0Cuts : Marks := [([], [(479457, 921839868, 2), (493461, 921814846, 1)]),
  ([], []),
  ([], [(1161616, 920706278, 25), (1283172, 920521065, 17), (1531176, 920157266, 2)]),
  ([], [(1614071, 920039688, 29), (1747301, 919854747, 21), (2043788, 919460133, 3)]),
  ([], []),
  ([], [(2658950, 918708940, 29), (2981783, 918347240, 10)]),
  ([], []),
  ([], [])]

theorem right81_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 81) (unitS 81) (2^23) 19 14 14 [(0, 14)] []
  right81_0Cuts 0 8 = true :=
  by decide +kernel

theorem right81_0Table : hardAll false 81 (0) [] = true :=
  by decide +kernel

theorem right81_0Codes0 : codesOn false 81 (0) 0 10 right81_0Cuts = true :=
  by decide +kernel

theorem right81_0Codes : codes false 81 (0) right81_0Cuts = true :=
  codes_all (n := 10) right81_0Codes0 (by decide +kernel)

def right81_1Cuts : Marks := [([], []),
  ([], []),
  ([], [(5444923, 916143336, 19), (5762781, 915914823, 0)]),
  ([], [(5900056, 915819276, 23)]),
  ([], [(6355458, 915515050, 28)]),
  ([], []),
  ([], [(7789972, 914668683, 4)]),
  ([], [(8296846, 914404421, 5)])]

theorem right81_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 81) (unitS 81) (2^23) 19 14 14 [(0, 14)] []
  right81_1Cuts 8 16 = true :=
  by decide +kernel

theorem right81_1Table : hardAll false 81 (0) [] = true :=
  by decide +kernel

theorem right81_1Codes0 : codesOn false 81 (0) 0 6 right81_1Cuts = true :=
  by decide +kernel

theorem right81_1Codes : codes false 81 (0) right81_1Cuts = true :=
  codes_all (n := 6) right81_1Codes0 (by decide +kernel)

def right82_0Cuts : Marks := [([(32, .cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell) .cell) .cell) .cell) .cell)
  .cell) .cell) .cell)], []),
  ([], [(711273, 913046943, 20), (941647, 912665074, 6)]),
  ([], [(1425168, 911921889, 9)]),
  ([], [(1729808, 911490122, 22)]),
  ([], [(2558875, 910436768, 3)]),
  ([], [(2624102, 910360625, 31), (2695250, 910278592, 27), (2796228, 910163958, 21)]),
  ([], []),
  ([], [(3872128, 909059786, 19), (4031838, 908912184, 9), (4135255, 908818617, 3)])]

theorem right82_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 82) (unitS 82) (2^23) 19 14 14 [(0, 3), (0,
  4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [] right82_0Cuts 0 8 = true :=
  by decide +kernel

theorem right82_0Table : hardAll false 82 (0) [] = true :=
  by decide +kernel

theorem right82_0Codes0 : codesOn false 82 (0) 0 11 right82_0Cuts = true :=
  by decide +kernel

theorem right82_0Codes : codes false 82 (0) right82_0Cuts = true :=
  codes_all (n := 11) right82_0Codes0 (by decide +kernel)

def right82_1Cuts : Marks := [([], [(4207147, 908754477, 31), (4573531, 908438652, 8), (4624852, 908395832, 5)]),
  ([], []),
  ([], []),
  ([], [(5908700, 907424702, 23), (6049140, 907328950, 14)]),
  ([(14, .cols .cell .cell)], [(6630854, 906951408, 11)]),
  ([], [(6920084, 906774371, 25)]),
  ([], [(7519810, 906427796, 21)]),
  ([], [])]

theorem right82_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 82) (unitS 82) (2^23) 19 14 14 [(0, 13), (0,
  14)] [] right82_1Cuts 8 16 = true :=
  by decide +kernel

theorem right82_1Table : hardAll false 82 (0) [] = true :=
  by decide +kernel

theorem right82_1Codes0 : codesOn false 82 (0) 0 8 right82_1Cuts = true :=
  by decide +kernel

theorem right82_1Codes : codes false 82 (0) right82_1Cuts = true :=
  codes_all (n := 8) right82_1Codes0 (by decide +kernel)

end AsIf.Trigamma
