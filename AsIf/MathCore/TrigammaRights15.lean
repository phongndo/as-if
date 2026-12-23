import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from 2^-22 to 2^33, part 15, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def right70_1Cuts : Marks := [([], [(4252499, 1009435591, 28), (4695413, 1009054849, 1)]),
  ([], [(4925813, 1008866856, 19), (5142812, 1008695680, 6)]),
  ([], [(5473832, 1008444932, 17), (5680356, 1008294496, 5)]),
  ([], [(6220928, 1007920956, 4)]),
  ([], [(6631473, 1007655310, 11), (6718296, 1007600988, 5)]),
  ([], [(6910369, 1007483015, 26)]),
  ([], [(7636239, 1007062821, 13), (7836883, 1006953332, 1)]),
  ([], [])]

theorem right70_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 70) (unitS 70) (2^23) 19 14 14 [(0, 14)]
  [5226521] right70_1Cuts 8 16 = true :=
  by decide +kernel

theorem right70_1Table : hardAll false 70 (0) [5226521] = true :=
  by decide +kernel

theorem right70_1Codes0 : codesOn false 70 (0) 0 12 right70_1Cuts = true :=
  by decide +kernel

theorem right70_1Codes : codes false 70 (0) right70_1Cuts = true :=
  codes_all (n := 12) right70_1Codes0 (by decide +kernel)

def right71_0Cuts : Marks := [([(30, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell)], [(290026, 1006133676, 14), (328806, 1006060989, 11), (410323, 1005910298, 6)]),
  ([], []),
  ([], [(1124213, 1004701328, 27), (1165399, 1004637112, 24), (1282848, 1004456999, 17)]),
  ([], [(1890764, 1003590734, 12)]),
  ([], []),
  ([], [(2975178, 1002276260, 10), (3065397, 1002178149, 4)]),
  ([], []),
  ([], [])]

theorem right71_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 71) (unitS 71) (2^23) 19 14 14 [(0, 10), (0,
  11), (0, 12), (0, 13), (0, 14)] [854505] right71_0Cuts 0 8 = true :=
  by decide +kernel

theorem right71_0Table : hardAll false 71 (0) [854505] = true :=
  by decide +kernel

theorem right71_0Codes0 : codesOn false 71 (0) 0 9 right71_0Cuts = true :=
  by decide +kernel

theorem right71_0Codes : codes false 71 (0) right71_0Cuts = true :=
  codes_all (n := 9) right71_0Codes0 (by decide +kernel)

def right71_1Cuts : Marks := [([], [(4252544, 1001017933, 28), (4438416, 1000855773, 17), (4649815, 1000676975, 4)]),
  ([], [(5047403, 1000355980, 11)]),
  ([], []),
  ([], []),
  ([], [(6327940, 999440282, 29), (6539934, 999303878, 16)]),
  ([], []),
  ([], []),
  ([], [])]

theorem right71_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 71) (unitS 71) (2^23) 19 14 14 [(0, 14)] []
  right71_1Cuts 8 16 = true :=
  by decide +kernel

theorem right71_1Table : hardAll false 71 (0) [] = true :=
  by decide +kernel

theorem right71_1Codes0 : codesOn false 71 (0) 0 6 right71_1Cuts = true :=
  by decide +kernel

theorem right71_1Codes : codes false 71 (0) right71_1Cuts = true :=
  codes_all (n := 6) right71_1Codes0 (by decide +kernel)

def right72_0Cuts : Marks := [([], [(48996, 998179360, 29), (295222, 997704598, 13), (314336, 997668869, 12)]),
  ([], [(874744, 996686973, 10)]),
  ([], []),
  ([], [(1752192, 995367925, 21), (1773589, 995338609, 19)]),
  ([], [(2523064, 994384406, 6)]),
  ([], [(2718179, 994157152, 26), (2726921, 994147156, 25)]),
  ([], [(3524245, 993297318, 8)]),
  ([], [])]

theorem right72_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 72) (unitS 72) (2^23) 19 14 14 [(0, 14)] []
  right72_0Cuts 0 8 = true :=
  by decide +kernel

theorem right72_0Table : hardAll false 72 (0) [] = true :=
  by decide +kernel

theorem right72_0Codes0 : codesOn false 72 (0) 0 10 right72_0Cuts = true :=
  by decide +kernel

theorem right72_0Codes : codes false 72 (0) right72_0Cuts = true :=
  codes_all (n := 10) right72_0Codes0 (by decide +kernel)

def right72_1Cuts : Marks := [([], [(4323715, 992552366, 24), (4393246, 992491987, 19), (4714156, 992221632, 0)]),
  ([], []),
  ([], []),
  ([], [(5900381, 991327805, 23), (6101428, 991190834, 11)]),
  ([], [(6708908, 990799156, 6)]),
  ([], []),
  ([], []),
  ([], [])]

theorem right72_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 72) (unitS 72) (2^23) 19 14 14 [(0, 14)] []
  right72_1Cuts 8 16 = true :=
  by decide +kernel

theorem right72_1Table : hardAll false 72 (0) [] = true :=
  by decide +kernel

theorem right72_1Codes0 : codesOn false 72 (0) 0 6 right72_1Cuts = true :=
  by decide +kernel

theorem right72_1Codes : codes false 72 (0) right72_1Cuts = true :=
  codes_all (n := 6) right72_1Codes0 (by decide +kernel)

end AsIf.Trigamma
