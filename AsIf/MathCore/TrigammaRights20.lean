import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from 2^-22 to 2^33, part 20, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def right83_0Cuts : Marks := [([(32, .cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell) .cell) .cell) .cell)
  .cell) .cell) .cell) .cell) .cell)], [(145747, 905683164, 23), (276281, 905434736, 15), (288983, 905410961, 14), (361308, 905276902, 9)]),
  ([], [(756443, 904581932, 17)]),
  ([], [(1122888, 903989027, 27)]),
  ([], [(1939499, 902819108, 9)]),
  ([], []),
  ([], [(2985841, 901565582, 9)]),
  ([], [(3242297, 901292760, 26), (3350716, 901181008, 19)]),
  ([], [(3724082, 900811468, 28)])]

theorem right83_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 83) (unitS 83) (2^23) 19 14 14 [(0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [] right83_0Cuts 0 8 = true :=
  by decide +kernel

theorem right83_0Table : hardAll false 83 (0) [] = true :=
  by decide +kernel

theorem right83_0Codes0 : codesOn false 83 (0) 0 11 right83_0Cuts = true :=
  by decide +kernel

theorem right83_0Codes : codes false 83 (0) right83_0Cuts = true :=
  codes_all (n := 11) right83_0Codes0 (by decide +kernel)

def right83_1Cuts : Marks := [([], [(4613944, 900016290, 6), (4626648, 900005725, 5)]),
  ([], [(5033176, 899678205, 12), (5209357, 899542347, 2)]),
  ([], []),
  ([], [(6200280, 898839349, 5)]),
  ([], [(6655960, 898547157, 9)]),
  ([], [(6863420, 898419914, 29)]),
  ([], []),
  ([], [(8340742, 897605062, 2)])]

theorem right83_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 83) (unitS 83) (2^23) 19 14 14 [(0, 14)] []
  right83_1Cuts 8 16 = true :=
  by decide +kernel

theorem right83_1Table : hardAll false 83 (0) [] = true :=
  by decide +kernel

theorem right83_1Codes0 : codesOn false 83 (0) 0 8 right83_1Cuts = true :=
  by decide +kernel

theorem right83_1Codes : codes false 83 (0) right83_1Cuts = true :=
  codes_all (n := 8) right83_1Codes0 (by decide +kernel)

def right84_0Cuts : Marks := [([(32, .cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell) .cell)
  .cell) .cell) .cell) .cell) .cell) .cell) .cell) (.cols .cell .cell)) (.cols .cell .cell))], [(74243, 897433881, 27), (91316, 897400398, 26),
  (432407, 896758642, 5), (511049, 896617657, 0)]),
  ([], [(638132, 896395022, 25), (791176, 896135088, 15), (981575, 895823562, 4)]),
  ([], [(1087757, 895655267, 29), (1101445, 895633847, 28), (1223599, 895445383, 21), (1372425, 895222144, 12), (1498067, 895038914, 4)]),
  ([], [(1599389, 894894507, 30), (1829555, 894577112, 16)]),
  ([], [(2102229, 894219122, 31), (2153941, 894153319, 28), (2247931, 894035356, 22), (2507939, 893719632, 6), (2583432, 893630766, 2)]),
  ([], [(2796208, 893386750, 21), (2828214, 893350847, 19), (2853861, 893322223, 17), (2954091, 893211604, 11), (2985837, 893176975, 9), (3035020,
  893123703, 6)]),
  ([], [(3242293, 892904153, 26), (3275156, 892870060, 24)]),
  ([], [(3689111, 892456498, 30)])]

theorem right84_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 84) (unitS 84) (2^23) 19 14 14 [(0, 0), (0,
  1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 14)] [] right84_0Cuts 0 8 = true :=
  by decide +kernel

theorem right84_0Table : hardAll false 84 (0) [] = true :=
  by decide +kernel

theorem right84_0Codes0 : codesOn false 84 (0) 0 28 right84_0Cuts = true :=
  by decide +kernel

theorem right84_0Codes : codes false 84 (0) right84_0Cuts = true :=
  codes_all (n := 28) right84_0Codes0 (by decide +kernel)

def right84_1Cuts : Marks := [([], [(4260037, 891930528, 27), (4341191, 891859594, 23), (4613940, 891627683, 6), (4626644, 891617118, 5)]),
  ([], [(5033172, 891289598, 12), (5209353, 891153740, 2), (5225020, 891141828, 1)]),
  ([], [(5286941, 891095019, 29), (5299473, 891085597, 28), (5397801, 891012265, 22), (5520711, 890922058, 15)]),
  ([], [(6038497, 890558917, 15), (6194861, 890454323, 5), (6200276, 890450742, 5)]),
  ([], [(6313081, 890376721, 30), (6370959, 890339182, 27), (6444151, 890292130, 22), (6554060, 890222340, 15), (6655956, 890158550, 9)]),
  ([], [(7110347, 889884292, 14), (7228361, 889815673, 6)]),
  ([], [(7344117, 889749367, 31), (7350847, 889745542, 31), (7405331, 889714696, 28)]),
  ([(1, .cols .cell (.cols .cell .cell))], [(8139323, 889318972, 15), (8258051, 889258240, 7), (8340738, 889216454, 2)])]

theorem right84_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 84) (unitS 84) (2^23) 19 14 14 [(0, 12), (0,
  13), (0, 14)] [] right84_1Cuts 8 16 = true :=
  by decide +kernel

theorem right84_1Table : hardAll false 84 (0) [] = true :=
  by decide +kernel

theorem right84_1Codes0 : codesOn false 84 (0) 0 27 right84_1Cuts = true :=
  by decide +kernel

theorem right84_1Codes : codes false 84 (0) right84_1Cuts = true :=
  codes_all (n := 27) right84_1Codes0 (by decide +kernel)

end AsIf.Trigamma
