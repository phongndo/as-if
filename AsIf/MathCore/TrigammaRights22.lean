import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from 2^-22 to 2^33, part 22, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def right86_1Cuts : Marks := [([], [(4260034, 875153312, 27), (4341188, 875082379, 23), (4613937, 874850467, 6), (4626641, 874839902, 5)]),
  ([], [(5033169, 874512382, 12), (5209350, 874376524, 2), (5225017, 874364613, 1)]),
  ([], [(5286938, 874317804, 29), (5299470, 874308382, 28), (5397798, 874235050, 22), (5520708, 874144843, 15)]),
  ([], [(6038494, 873781702, 15), (6194858, 873677108, 5), (6200273, 873673526, 5)]),
  ([], [(6313078, 873599506, 30), (6554057, 873445124, 15), (6655953, 873381334, 9)]),
  ([], [(7228358, 873038458, 6)]),
  ([], [(7344114, 872972152, 31)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], [(8388606, 872415234, 0)])]

theorem right86_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 86) (unitS 86) (2^23) 19 14 14 [(0, 11), (0,
  12), (0, 13), (0, 14)] [6370956, 6444148, 7110344, 7350844, 7405328, 8139320, 8258048] right86_1Cuts 8 16 = true :=
  by decide +kernel

theorem right86_1Table : hardAll false 86 (0) [6370956, 6444148, 7110344, 7350844, 7405328, 8139320, 8258048] = true :=
  by decide +kernel

theorem right86_1Codes0 : codesOn false 86 (0) 0 20 right86_1Cuts = true :=
  by decide +kernel

theorem right86_1Codes : codes false 86 (0) right86_1Cuts = true :=
  codes_all (n := 20) right86_1Codes0 (by decide +kernel)

def right87_0Cuts : Marks := [([(31, .cell), (32, .cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell)
  .cell) .cell) .cell) .cell) .cell) .cell) .cell) .cell) .cell) .cell) .cell)], [(170851, 872080352, 21)]),
  ([], []),
  ([], [(1276150, 870199943, 18), (1561355, 869782540, 0)]),
  ([], []),
  ([], [(2340160, 868755785, 17), (2609220, 868434861, 0)]),
  ([], [(2750273, 868272813, 24)]),
  ([], []),
  ([], [])]

theorem right87_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 87) (unitS 87) (2^23) 19 14 14 [(0, 0), (0,
  1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [0] right87_0Cuts 0 8 = true :=
  by decide +kernel

theorem right87_0Table : hardAll false 87 (0) [0] = true :=
  by decide +kernel

theorem right87_0Codes0 : codesOn false 87 (0) 0 6 right87_0Cuts = true :=
  by decide +kernel

theorem right87_0Codes : codes false 87 (0) right87_0Cuts = true :=
  codes_all (n := 6) right87_0Codes0 (by decide +kernel)

def right87_1Cuts : Marks := [([], [(4246189, 866776897, 28), (4408237, 866635844, 18)]),
  ([], [(4729161, 866366784, 31)]),
  ([], [(5755917, 865587978, 0)]),
  ([], [(6173319, 865302774, 7)]),
  ([], []),
  ([], []),
  ([], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], [(8053728, 864197475, 20)])]

theorem right87_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 87) (unitS 87) (2^23) 19 14 14 [(0, 11), (0,
  12), (0, 13), (0, 14)] [] right87_1Cuts 8 16 = true :=
  by decide +kernel

theorem right87_1Table : hardAll false 87 (0) [] = true :=
  by decide +kernel

theorem right87_1Codes0 : codesOn false 87 (0) 0 6 right87_1Cuts = true :=
  by decide +kernel

theorem right87_1Codes : codes false 87 (0) right87_1Cuts = true :=
  codes_all (n := 6) right87_1Codes0 (by decide +kernel)

def right88_0Cuts : Marks := [([(32, .cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) .cell)
  .cell) .cell) .cell) .cell) .cell) .cell) .cell) .cell) .cell)], [(1, 864026623, 31), (2, 864026621, 31), (3, 864026619, 31), (157975, 863716515,
  22), (397097, 863268327, 7)]),
  ([], [(662018, 862799436, 23), (671087, 862783871, 23), (766508, 862621959, 17), (774799, 862608050, 16), (830670, 862514974, 13)]),
  ([], [(1158676, 861990510, 25), (1215841, 861902773, 21)]),
  ([], []),
  ([], []),
  ([], [(2692145, 859950484, 27)]),
  ([], []),
  ([], [])]

theorem right88_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 88) (unitS 88) (2^23) 19 14 14 [(0, 0), (0,
  1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [2121578] right88_0Cuts 0 8 = true :=
  by decide +kernel

theorem right88_0Table : hardAll false 88 (0) [2121578] = true :=
  by decide +kernel

theorem right88_0Codes0 : codesOn false 88 (0) 0 13 right88_0Cuts = true :=
  by decide +kernel

theorem right88_0Codes : codes false 88 (0) right88_0Cuts = true :=
  codes_all (n := 13) right88_0Codes0 (by decide +kernel)

def right88_1Cuts : Marks := [([], []),
  ([], [(5100987, 857682448, 8)]),
  ([], [(5281835, 857544429, 29)]),
  ([], []),
  ([], []),
  ([], [(7053923, 856363037, 17), (7139325, 856312913, 12)]),
  ([], [(7508355, 856102514, 21)]),
  ([], [])]

theorem right88_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 88) (unitS 88) (2^23) 19 14 14 [(0, 14)]
  [4471440] right88_1Cuts 8 16 = true :=
  by decide +kernel

theorem right88_1Table : hardAll false 88 (0) [4471440] = true :=
  by decide +kernel

theorem right88_1Codes0 : codesOn false 88 (0) 0 5 right88_1Cuts = true :=
  by decide +kernel

theorem right88_1Codes : codes false 88 (0) right88_1Cuts = true :=
  codes_all (n := 5) right88_1Codes0 (by decide +kernel)

end AsIf.Trigamma
