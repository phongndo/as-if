import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from 2^-22 to 2^33, part 5, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def right50_0Cuts : Marks := [([], [(40460, 1300073563, 29), (225574, 1299367077, 18), (295456, 1299112046, 13), (368732, 1298851159, 9), (392918, 1298766479, 8)]),
  ([], [(608365, 1298042039, 26), (641167, 1297936266, 24), (701063, 1297746074, 21), (712891, 1297708959, 20), (737046, 1297633611, 19), (756979,
  1297571882, 17), (808836, 1297413167, 14), (862807, 1297250806, 11)]),
  ([], [(1202041, 1296292256, 22)]),
  ([], [(1697126, 1295063080, 24), (1738099, 1294969353, 21), (1820215, 1294784897, 16)]),
  ([], [(2258075, 1293872307, 22)]),
  ([], [(2747437, 1292977042, 24), (2913571, 1292699223, 14), (3120753, 1292369478, 1)]),
  ([(13, .cell)], [(3432975, 1291904917, 14), (3483583, 1291820465, 11)]),
  ([], [(3727682, 1291152280, 28), (4029262, 1290380542, 10)])]

theorem right50_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 382, byValue 18⟩ (above 90 14 10) 5 (unitN 50) (unitS 50) (2^23) 19 14 14 [(0, 14)] []
  right50_0Cuts 0 8 = true :=
  by decide +kernel

theorem right50_0Table : hardAll false 50 (0) [] = true :=
  by decide +kernel

theorem right50_0Codes0 : codesOn false 50 (0) 0 25 right50_0Cuts = true :=
  by decide +kernel

theorem right50_0Codes : codes false 50 (0) right50_0Cuts = true :=
  codes_all (n := 25) right50_0Codes0 (by decide +kernel)

def right50_1Cuts : Marks := [([], [(4346605, 1289626937, 22), (4447308, 1289399398, 16), (4457249, 1289377227, 15)]),
  ([], []),
  ([], [(5292560, 1287683303, 28), (5668792, 1287017090, 6)]),
  ([], [(5951987, 1286549829, 20), (6032473, 1286422029, 15)]),
  ([], []),
  ([], []),
  ([], [(7610495, 1284292822, 15)]),
  ([], [])]

theorem right50_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 382, byValue 18⟩ (above 90 14 10) 5 (unitN 50) (unitS 50) (2^23) 19 14 14 [(0, 14)]
  [7672912] right50_1Cuts 8 16 = true :=
  by decide +kernel

theorem right50_1Table : hardAll false 50 (0) [7672912] = true :=
  by decide +kernel

theorem right50_1Codes0 : codesOn false 50 (0) 0 8 right50_1Cuts = true :=
  by decide +kernel

theorem right50_1Codes : codes false 50 (0) right50_1Cuts = true :=
  codes_all (n := 8) right50_1Codes0 (by decide +kernel)

def right51_0Cuts : Marks := [([(31, .cell)], [(26919, 1283349864, 30), (34549, 1283319678, 29), (129874, 1282949349, 24), (296879, 1282329701, 13), (363960, 1282090734, 9),
  (388391, 1282005059, 8), (481743, 1281684190, 2), (506456, 1281600932, 1)]),
  ([], [(577012, 1281367010, 28), (707418, 1280948900, 20), (725927, 1280891005, 19), (905051, 1280348478, 8), (1000743, 1280071288, 2)]),
  ([], [(1356334, 1279111813, 13), (1394311, 1279015479, 10)]),
  ([], [(2066815, 1277479627, 1)]),
  ([], [(2121725, 1277367078, 30)]),
  ([], []),
  ([(11, .cols .cell .cell)], [(3473129, 1275070603, 12)]),
  ([], [])]

theorem right51_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 380, byValue 18⟩ (above 90 14 10) 5 (unitN 51) (unitS 51) (2^23) 19 14 14 [(0, 13),
  (0, 14)] [] right51_0Cuts 0 8 = true :=
  by decide +kernel

theorem right51_0Table : hardAll false 51 (0) [] = true :=
  by decide +kernel

theorem right51_0Codes0 : codesOn false 51 (0) 0 18 right51_0Cuts = true :=
  by decide +kernel

theorem right51_0Codes : codes false 51 (0) right51_0Cuts = true :=
  codes_all (n := 18) right51_0Codes0 (by decide +kernel)

def right51_1Cuts : Marks := [([], [(4714069, 1272044587, 0)]),
  ([(29, .cols .cell .cell)], [(4765728, 1271936775, 29)]),
  ([], [(5471456, 1270582540, 18)]),
  ([], [(5829236, 1269971722, 28), (6237073, 1269329382, 3), (6282497, 1269261136, 0)]),
  ([], []),
  ([], []),
  ([], [(7444198, 1267710399, 25)]),
  ([], [(8041044, 1267038480, 21)])]

theorem right51_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 380, byValue 18⟩ (above 90 14 10) 5 (unitN 51) (unitS 51) (2^23) 19 14 14 [(0, 13),
  (0, 14)] [] right51_1Cuts 8 16 = true :=
  by decide +kernel

theorem right51_1Table : hardAll false 51 (0) [] = true :=
  by decide +kernel

theorem right51_1Codes0 : codesOn false 51 (0) 0 8 right51_1Cuts = true :=
  by decide +kernel

theorem right51_1Codes : codes false 51 (0) right51_1Cuts = true :=
  codes_all (n := 8) right51_1Codes0 (by decide +kernel)

end AsIf.Trigamma
