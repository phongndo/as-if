import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from 2^-22 to 2^33, part 1, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def right42_0Cuts : Marks := [([(32, .cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) .cell)
  .cell) .cell) .cell) .cell) .cell) .cell) .cell) .cell) .cell)], [(0, 1434451968, 31), (248166, 1433501679, 16), (297412, 1433322724, 13), (353965,
  1433120934, 10), (416872, 1432901025, 6), (427547, 1432864175, 5), (448869, 1432790968, 4), (524100, 1432536857, 0)]),
  ([], [(709942, 1431935927, 20), (871726, 1431441977, 10)]),
  ([], [(1364965, 1430084765, 12), (1471034, 1429819190, 6), (1530303, 1429674489, 2)]),
  ([], [(1681473, 1429316917, 25), (1750304, 1429159381, 21), (2050057, 1428509274, 2)]),
  ([], [(2185721, 1428233053, 26), (2188584, 1428227339, 26), (2238992, 1428127472, 23), (2265902, 1428074738, 21), (2503362, 1427626212, 7), (2612607,
  1427429552, 0)]),
  ([], [(3120833, 1426587081, 1)]),
  ([], [(3586709, 1425750914, 5)]),
  ([], [(3950385, 1424794661, 14)])]

theorem right42_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 398, byValue 18⟩ (above 90 14 10) 5 (unitN 42) (unitS 42) (2^23) 19 14 14 [(0, 0), (0,
  1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [] right42_0Cuts 0 8 = true :=
  by decide +kernel

theorem right42_0Table : hardAll false 42 (0) [] = true :=
  by decide +kernel

theorem right42_0Codes0 : codesOn false 42 (0) 0 25 right42_0Cuts = true :=
  by decide +kernel

theorem right42_0Codes : codes false 42 (0) right42_0Cuts = true :=
  codes_all (n := 25) right42_0Codes0 (by decide +kernel)

def right42_1Cuts : Marks := [([], []),
  ([], [(4948142, 1422560995, 17), (5213833, 1422047476, 1)]),
  ([], [(5544166, 1421449530, 13)]),
  ([], []),
  ([], [(6464662, 1419988652, 21), (6490133, 1419952040, 19)]),
  ([], [(7269488, 1418916709, 4)]),
  ([], [(7769259, 1418330166, 5), (7792672, 1418304013, 4)]),
  ([], [])]

theorem right42_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 398, byValue 18⟩ (above 90 14 10) 5 (unitN 42) (unitS 42) (2^23) 19 14 14 [(0, 14)] []
  right42_1Cuts 8 16 = true :=
  by decide +kernel

theorem right42_1Table : hardAll false 42 (0) [] = true :=
  by decide +kernel

theorem right42_1Codes0 : codesOn false 42 (0) 0 8 right42_1Cuts = true :=
  by decide +kernel

theorem right42_1Codes : codes false 42 (0) right42_1Cuts = true :=
  codes_all (n := 8) right42_1Codes0 (by decide +kernel)

def right43_0Cuts : Marks := [([(32, .cols (.cols .cell .cell) .cell)], [(158742, 1417057363, 22), (286525, 1416584807, 14), (297412, 1416545508, 13), (353965, 1416343719, 10),
  (366498, 1416299527, 9), (396005, 1416196232, 7), (416872, 1416123810, 6), (448157, 1416016188, 4), (448869, 1416013753, 4), (524100, 1415759641,
  0)]),
  ([], [(709942, 1415158712, 20), (743607, 1415053760, 18), (789225, 1414913384, 15), (933542, 1414482782, 7)]),
  ([], [(1408577, 1413197308, 10), (1470178, 1413044083, 6)]),
  ([], [(1663045, 1412582429, 26), (1707222, 1412480392, 23), (1919401, 1412008459, 10), (1945193, 1411953064, 9)]),
  ([], [(2103745, 1411621465, 31), (2342052, 1411150438, 17)]),
  ([], []),
  ([], [(3254315, 1409606683, 25)]),
  ([], [])]

theorem right43_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 396, byValue 18⟩ (above 90 14 10) 5 (unitN 43) (unitS 43) (2^23) 19 14 14 [(0, 12),
  (0, 13), (0, 14)] [] right43_0Cuts 0 8 = true :=
  by decide +kernel

theorem right43_0Table : hardAll false 43 (0) [] = true :=
  by decide +kernel

theorem right43_0Codes0 : codesOn false 43 (0) 0 23 right43_0Cuts = true :=
  by decide +kernel

theorem right43_0Codes : codes false 43 (0) right43_0Cuts = true :=
  codes_all (n := 23) right43_0Codes0 (by decide +kernel)

def right43_1Cuts : Marks := [([], [(4547051, 1406619759, 10), (4567413, 1406575440, 9)]),
  ([], [(5227718, 1405244246, 0)]),
  ([], [(5317242, 1405078420, 27)]),
  ([], []),
  ([], [(6564775, 1403068609, 15)]),
  ([], [(6903227, 1402606350, 26), (6964247, 1402526244, 22)]),
  ([], []),
  ([], [(8054783, 1401241596, 20)])]

theorem right43_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 396, byValue 18⟩ (above 90 14 10) 5 (unitN 43) (unitS 43) (2^23) 19 14 14 [(0, 14)]
  [7988479] right43_1Cuts 8 16 = true :=
  by decide +kernel

theorem right43_1Table : hardAll false 43 (0) [7988479] = true :=
  by decide +kernel

theorem right43_1Codes0 : codesOn false 43 (0) 0 8 right43_1Cuts = true :=
  by decide +kernel

theorem right43_1Codes : codes false 43 (0) right43_1Cuts = true :=
  codes_all (n := 8) right43_1Codes0 (by decide +kernel)

end AsIf.Trigamma
