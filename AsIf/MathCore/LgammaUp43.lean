import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf`: positive inputs. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 166, part 0. -/
def p166_0 : Marks := [
    ([(3, (.cols .cell .cell)), (19, (.cols .cell .cell))],
      [(118668, 1431523953, 30), (141806, 1431563068, 29), (291871, 1431816849, 27), (579379, 1432303515, 23), (869395, 1432795011, 18),
      (887171, 1432825156, 18), (904362, 1432854310, 18), (930503, 1432898646, 17), (977355, 1432978119, 17), (1021647, 1433053264, 16),
      (1126039, 1433230426, 14), (1234186, 1433414035, 13), (1244559, 1433431649, 13), (1261563, 1433460527, 12), (1458641, 1433795349, 9),
      (1484131, 1433838674, 9), (1599613, 1434035004, 7), (1610464, 1434053455, 7), (1723885, 1434246370, 5), (1911975, 1434509215, 2),
      (1925121, 1434520406, 2)])]

def p166_0h : List Nat := []

theorem p166_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 505, byPair 0 30 0⟩ 5 103 21 16 16 [(0, 16), (0, 15)] p166_0h p166_0 0 1 = true := by decide +kernel
theorem p166_0_runs : codes false 103 0 p166_0 = true := by decide +kernel
theorem p166_0_hard : hardAll 12 false 103 0 p166_0h = true := by decide +kernel

/-- The exponent field 166, part 1. -/
def p166_1 : Marks := [
    ([],
      [(2143435, 1434706312, 31), (2303572, 1434842769, 28), (2385280, 1434912422, 27), (3090218, 1435514154, 16), (3118446, 1435538278, 16),
      (3386233, 1435767239, 12), (3978382, 1436274203, 3)])]

def p166_1h : List Nat := []

theorem p166_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 505, byPair 0 30 0⟩ 5 103 21 16 16 [(0, 16), (0, 15)] p166_1h p166_1 1 2 = true := by decide +kernel
theorem p166_1_runs : codes false 103 0 p166_1 = true := by decide +kernel
theorem p166_1_hard : hardAll 12 false 103 0 p166_1h = true := by decide +kernel

/-- The exponent field 166, part 2. -/
def p166_2 : Marks := [
    ([],
      [(4407743, 1436642354, 28), (4683969, 1436879440, 24), (4728205, 1436917424, 23), (4909931, 1437073519, 21), (5464241, 1437550123, 12),
      (6116195, 1438111568, 2)])]

def p166_2h : List Nat := []

theorem p166_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 505, byPair 0 30 0⟩ 5 103 21 16 16 [(0, 16), (0, 15)] p166_2h p166_2 2 3 = true := by decide +kernel
theorem p166_2_runs : codes false 103 0 p166_2 = true := by decide +kernel
theorem p166_2_hard : hardAll 12 false 103 0 p166_2h = true := by decide +kernel

/-- The exponent field 166, part 3. -/
def p166_3 : Marks := [
    ([],
      [(6339310, 1438303922, 31), (6392057, 1438349412, 30), (6740029, 1438649655, 25), (7582509, 1439377605, 12), (7583375, 1439378355, 12),
      (7742006, 1439515578, 9), (7774990, 1439544117, 9), (8030737, 1439765470, 5)])]

def p166_3h : List Nat := []

theorem p166_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 505, byPair 0 30 0⟩ 5 103 21 16 16 [(0, 16), (0, 15)] p166_3h p166_3 3 4 = true := by decide +kernel
theorem p166_3_runs : codes false 103 0 p166_3 = true := by decide +kernel
theorem p166_3_hard : hardAll 12 false 103 0 p166_3h = true := by decide +kernel

/-- The exponent field 167, part 0. -/
def p167_0 : Marks := [
    ([],
      [(403215, 1440774736, 25), (422270, 1440807813, 25), (718964, 1441323164, 21), (872650, 1441590352, 18), (942194, 1441711310, 17),
      (988394, 1441791682, 16), (1368080, 1442452746, 11), (1402582, 1442512862, 10), (1429056, 1442558997, 10), (2028175, 1443222388, 1),
      (2045876, 1443237845, 0)])]

def p167_0h : List Nat := []

theorem p167_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 506, byPair 0 30 0⟩ 5 104 21 16 16 [(0, 16)] p167_0h p167_0 0 1 = true := by decide +kernel
theorem p167_0_runs : codes false 104 0 p167_0 = true := by decide +kernel
theorem p167_0_hard : hardAll 12 false 104 0 p167_0h = true := by decide +kernel

/-- The exponent field 167, part 1. -/
def p167_1 : Marks := [
    ([],
      [(2628051, 1443746730, 23), (2677243, 1443789774, 23), (2727700, 1443833932, 22), (2803730, 1443900484, 21), (2816425, 1443911598, 21),
      (3014195, 1444084796, 18), (3119825, 1444177346, 16), (3667197, 1444657417, 8), (4034135, 1444979677, 2)])]

def p167_1h : List Nat := []

theorem p167_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 506, byPair 0 30 0⟩ 5 104 21 16 16 [(0, 16)] p167_1h p167_1 1 2 = true := by decide +kernel
theorem p167_1_runs : codes false 104 0 p167_1 = true := by decide +kernel
theorem p167_1_hard : hardAll 12 false 104 0 p167_1h = true := by decide +kernel

/-- The exponent field 167, part 2. -/
def p167_2 : Marks := [
    ([],
      [(4295292, 1445209241, 30), (4944127, 1445780307, 20), (5177263, 1445985744, 17), (5203226, 1446008630, 16), (5701006, 1446447712, 9),
      (5832439, 1446563739, 7), (5883253, 1446608606, 6)])]

def p167_2h : List Nat := []

theorem p167_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 506, byPair 0 30 0⟩ 5 104 21 16 16 [(0, 16)] p167_2h p167_2 2 3 = true := by decide +kernel
theorem p167_2_runs : codes false 104 0 p167_2 = true := by decide +kernel
theorem p167_2_hard : hardAll 12 false 104 0 p167_2h = true := by decide +kernel

/-- The exponent field 167, part 3. -/
def p167_3 : Marks := [
    ([],
      [(6516349, 1447168088, 28), (7362177, 1447916872, 15), (7784129, 1448290948, 9), (7809937, 1448313840, 8), (7916554, 1448408419, 7)])]

def p167_3h : List Nat := []

theorem p167_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 506, byPair 0 30 0⟩ 5 104 21 16 16 [(0, 16)] p167_3h p167_3 3 4 = true := by decide +kernel
theorem p167_3_runs : codes false 104 0 p167_3 = true := by decide +kernel
theorem p167_3_hard : hardAll 12 false 104 0 p167_3h = true := by decide +kernel

/-- The exponent field 168, part 0. -/
def p168_0 : Marks := [
    ([(12, (.cols .cell .cell))],
      [(132973, 1449063690, 29), (372058, 1449488792, 26), (386245, 1449514031, 26), (393961, 1449527757, 25), (548124, 1449802106, 23),
      (629843, 1449947602, 22), (802736, 1450255577, 19), (912824, 1450451784, 18), (1062556, 1450718779, 15), (1273551, 1451095265, 12),
      (1536431, 1451396959, 8), (1813278, 1451644399, 4)])]

def p168_0h : List Nat := []

theorem p168_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 507, byPair 0 30 0⟩ 5 105 21 16 16 [(0, 16), (0, 15)] p168_0h p168_0 0 1 = true := by decide +kernel
theorem p168_0_runs : codes false 105 0 p168_0 = true := by decide +kernel
theorem p168_0_hard : hardAll 12 false 105 0 p168_0h = true := by decide +kernel

/-- The exponent field 168, part 1. -/
def p168_1 : Marks := [
    ([],
      [(3294920, 1452972510, 13)])]

def p168_1h : List Nat := []

theorem p168_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 507, byPair 0 30 0⟩ 5 105 21 16 16 [(0, 16), (0, 15)] p168_1h p168_1 1 2 = true := by decide +kernel
theorem p168_1_runs : codes false 105 0 p168_1 = true := by decide +kernel
theorem p168_1_hard : hardAll 12 false 105 0 p168_1h = true := by decide +kernel

/-- The exponent field 168, part 2. -/
def p168_2 : Marks := [
    ([],
      [(4259949, 1453840750, 30), (4646321, 1454189027, 25), (4699274, 1454236787, 24), (5226126, 1454712331, 16), (5575286, 1455027841, 10),
      (6109367, 1455510977, 2), (6131565, 1455531071, 2)])]

def p168_2h : List Nat := []

theorem p168_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 507, byPair 0 30 0⟩ 5 105 21 16 16 [(0, 16), (0, 15)] p168_2h p168_2 2 3 = true := by decide +kernel
theorem p168_2_runs : codes false 105 0 p168_2 = true := by decide +kernel
theorem p168_2_hard : hardAll 12 false 105 0 p168_2h = true := by decide +kernel

/-- The exponent field 168, part 3. -/
def p168_3 : Marks := [
    ([],
      [(6711285, 1456056214, 25), (6855255, 1456186739, 23), (7015716, 1456332264, 20), (7829212, 1457070837, 8)])]

def p168_3h : List Nat := []

theorem p168_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 507, byPair 0 30 0⟩ 5 105 21 16 16 [(0, 16), (0, 15)] p168_3h p168_3 3 4 = true := by decide +kernel
theorem p168_3_runs : codes false 105 0 p168_3 = true := by decide +kernel
theorem p168_3_hard : hardAll 12 false 105 0 p168_3h = true := by decide +kernel

end AsIf.Lgamma
