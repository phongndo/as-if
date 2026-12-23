import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf`: positive inputs. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 169, part 0. -/
def p169_0 : Marks := [
    ([(10, (.cols .cell .cell)), (14, (.cols .cell .cell)), (17, (.cols .cell .cell))],
      [(11876, 1457601065, 31), (139817, 1457833927, 29), (156105, 1457863580, 29), (287864, 1458103532, 27), (396319, 1458301139, 25),
      (442233, 1458384819, 25), (677805, 1458814396, 21), (986425, 1459377758, 16), (1002259, 1459406678, 16), (1030325, 1459457945, 16),
      (1066697, 1459524393, 15), (1105626, 1459595521, 15), (1463482, 1459933810, 9), (1497651, 1459965069, 9), (1504443, 1459971283, 9)])]

def p169_0h : List Nat := []

theorem p169_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 508, byPair 0 30 0⟩ 5 106 21 16 16 [(0, 16), (0, 15)] p169_0h p169_0 0 1 = true := by decide +kernel
theorem p169_0_runs : codes false 106 0 p169_0 = true := by decide +kernel
theorem p169_0_hard : hardAll 12 false 106 0 p169_0h = true := by decide +kernel

/-- The exponent field 169, part 1. -/
def p169_1 : Marks := [
    ([],
      [(2405921, 1460797302, 27), (2459952, 1460846886, 26), (2734372, 1461098854, 22), (2895834, 1461247206, 19), (4193124, 1462441691, 0)])]

def p169_1h : List Nat := []

theorem p169_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 508, byPair 0 30 0⟩ 5 106 21 16 16 [(0, 16), (0, 15)] p169_1h p169_1 1 2 = true := by decide +kernel
theorem p169_1_runs : codes false 106 0 p169_1 = true := by decide +kernel
theorem p169_1_hard : hardAll 12 false 106 0 p169_1h = true := by decide +kernel

/-- The exponent field 169, part 2. -/
def p169_2 : Marks := [
    ([],
      [(4227509, 1462473409, 31), (4467262, 1462694654, 27), (4966054, 1463155387, 20), (5180581, 1463353725, 16), (5237414, 1463406287, 16),
      (5314017, 1463477145, 14), (5890740, 1464011039, 6), (6008684, 1464120315, 4), (6115266, 1464219091, 2)])]

def p169_2h : List Nat := []

theorem p169_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 508, byPair 0 30 0⟩ 5 106 21 16 16 [(0, 16), (0, 15)] p169_2h p169_2 2 3 = true := by decide +kernel
theorem p169_2_runs : codes false 106 0 p169_2 = true := by decide +kernel
theorem p169_2_hard : hardAll 12 false 106 0 p169_2h = true := by decide +kernel

/-- The exponent field 169, part 3. -/
def p169_3 : Marks := [
    ([],
      [(6403518, 1464486351, 30), (6414579, 1464496610, 30), (7276643, 1465296947, 16), (7476123, 1465482358, 13), (7679941, 1465671882, 10),
      (7830228, 1465811682, 8), (8048615, 1466014905, 5)])]

def p169_3h : List Nat := []

theorem p169_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 508, byPair 0 30 0⟩ 5 106 21 16 16 [(0, 16), (0, 15)] p169_3h p169_3 3 4 = true := by decide +kernel
theorem p169_3_runs : codes false 106 0 p169_3 = true := by decide +kernel
theorem p169_3_hard : hardAll 12 false 106 0 p169_3h = true := by decide +kernel

/-- The exponent field 170, part 0. -/
def p170_0 : Marks := [
    ([(19, (.cols .cell .cell))],
      [(70148, 1466462165, 30), (355241, 1466993690, 26), (360919, 1467004282, 26), (439337, 1467150591, 25), (440800, 1467153320, 25),
      (544227, 1467346356, 23), (668227, 1467577888, 21), (737647, 1467707555, 20), (749493, 1467729686, 20), (857099, 1467930753, 18),
      (1551257, 1468618031, 8), (1795901, 1468847287, 4), (2011602, 1469049573, 1)])]

def p170_0h : List Nat := []

theorem p170_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 509, byPair 0 30 0⟩ 5 107 21 16 16 [(0, 16), (0, 15)] p170_0h p170_0 0 1 = true := by decide +kernel
theorem p170_0_runs : codes false 107 0 p170_0 = true := by decide +kernel
theorem p170_0_hard : hardAll 12 false 107 0 p170_0h = true := by decide +kernel

/-- The exponent field 170, part 1. -/
def p170_1 : Marks := [
    ([],
      [(2133384, 1469163843, 31), (2491654, 1469500268, 25), (2678381, 1469675755, 23), (2681385, 1469678579, 23), (2898744, 1469882981, 19),
      (3121193, 1470092306, 16), (3840783, 1470770346, 5), (3849499, 1470778567, 5)])]

def p170_1h : List Nat := []

theorem p170_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 509, byPair 0 30 0⟩ 5 107 21 16 16 [(0, 16), (0, 15)] p170_1h p170_1 1 2 = true := by decide +kernel
theorem p170_1_runs : codes false 107 0 p170_1 = true := by decide +kernel
theorem p170_1_hard : hardAll 12 false 107 0 p170_1h = true := by decide +kernel

/-- The exponent field 170, part 2. -/
def p170_2 : Marks := [
    ([],
      [(4532234, 1471423119, 26), (4680378, 1471563129, 24), (4963914, 1471831243, 20), (4966874, 1471834043, 20), (5070509, 1471932089, 18),
      (5595664, 1472429302, 10), (5825008, 1472646639, 7), (5981942, 1472795422, 4), (6209057, 1473010837, 1)])]

def p170_2h : List Nat := []

theorem p170_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 509, byPair 0 30 0⟩ 5 107 21 16 16 [(0, 16), (0, 15)] p170_2h p170_2 2 3 = true := by decide +kernel
theorem p170_2_runs : codes false 107 0 p170_2 = true := by decide +kernel
theorem p170_2_hard : hardAll 12 false 107 0 p170_2h = true := by decide +kernel

/-- The exponent field 170, part 3. -/
def p170_3 : Marks := [
    ([],
      [(6334111, 1473129496, 31), (6969088, 1473732508, 21), (6989787, 1473752179, 21), (7427036, 1474167915, 14), (7564601, 1474298789, 12),
      (8118773, 1474826383, 4), (8125099, 1474832409, 4), (8201580, 1474905269, 2)])]

def p170_3h : List Nat := []

theorem p170_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 509, byPair 0 30 0⟩ 5 107 21 16 16 [(0, 16), (0, 15)] p170_3h p170_3 3 4 = true := by decide +kernel
theorem p170_3_runs : codes false 107 0 p170_3 = true := by decide +kernel
theorem p170_3_hard : hardAll 12 false 107 0 p170_3h = true := by decide +kernel

/-- The exponent field 171, part 0. -/
def p171_0 : Marks := [
    ([(21, (.cols .cell .cell)), (22, (.cols .cell (.cols (.cols .cell .cell) .cell)))],
      [(8799, 1475100261, 31), (152243, 1475373774, 29), (236375, 1475534263, 28), (344390, 1475740386, 26), (504303, 1476045698, 24),
      (643059, 1476310761, 22), (858526, 1476558819, 18), (904622, 1476602896, 18), (1097246, 1476787159, 15), (1219750, 1476904411, 13)])]

def p171_0h : List Nat := []

theorem p171_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 510, byPair 0 30 0⟩ 5 108 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p171_0h p171_0 0 1 = true := by decide +kernel
theorem p171_0_runs : codes false 108 0 p171_0 = true := by decide +kernel
theorem p171_0_hard : hardAll 12 false 108 0 p171_0h = true := by decide +kernel

/-- The exponent field 171, part 1. -/
def p171_1 : Marks := [
    ([],
      [(2332161, 1477971283, 28), (3205070, 1478811005, 15), (3228344, 1478833424, 14), (3617186, 1479208178, 8), (4127712, 1479700802, 1)])]

def p171_1h : List Nat := []

theorem p171_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 510, byPair 0 30 0⟩ 5 108 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p171_1h p171_1 1 2 = true := by decide +kernel
theorem p171_1_runs : codes false 108 0 p171_1 = true := by decide +kernel
theorem p171_1_hard : hardAll 12 false 108 0 p171_1h = true := by decide +kernel

/-- The exponent field 171, part 2. -/
def p171_2 : Marks := [
    ([],
      [(4892731, 1480440207, 21), (5207362, 1480744708, 16), (5612093, 1481136743, 10), (6133071, 1481641913, 2)])]

def p171_2h : List Nat := []

theorem p171_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 510, byPair 0 30 0⟩ 5 108 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p171_2h p171_2 2 3 = true := by decide +kernel
theorem p171_2_runs : codes false 108 0 p171_2 = true := by decide +kernel
theorem p171_2_hard : hardAll 12 false 108 0 p171_2h = true := by decide +kernel

/-- The exponent field 171, part 3. -/
def p171_3 : Marks := [
    ([],
      [(6364563, 1481866571, 30), (7274902, 1482751115, 16), (7395356, 1482868283, 15), (7406513, 1482879137, 14), (7983271, 1483440562, 6),
      (8238588, 1483689297, 2)])]

def p171_3h : List Nat := []

theorem p171_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 510, byPair 0 30 0⟩ 5 108 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p171_3h p171_3 3 4 = true := by decide +kernel
theorem p171_3_runs : codes false 108 0 p171_3 = true := by decide +kernel
theorem p171_3_hard : hardAll 12 false 108 0 p171_3h = true := by decide +kernel

end AsIf.Lgamma
