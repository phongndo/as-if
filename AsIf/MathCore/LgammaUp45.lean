import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf`: positive inputs. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 172, part 0. -/
def p172_0 : Marks := [
    ([(25, (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols (.cols .cell .cell) .cell) .cell)))],
      [(43091, 1483919518, 31), (62480, 1483957323, 31), (275720, 1484373296, 27), (425179, 1484665044, 25), (458106, 1484729341, 25),
      (505338, 1484802599, 24), (957152, 1485244179, 17), (1256688, 1485537307, 12), (1572025, 1485846213, 8), (1590550, 1485864370, 7),
      (1664024, 1485936396, 6), (1917032, 1486184541, 2), (1964585, 1486231202, 2), (1995003, 1486261054, 1)])]

def p172_0h : List Nat := [161504]

theorem p172_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 511, byPair 0 30 0⟩ 5 109 21 16 16 [(0, 16), (0, 14), (0, 13), (0, 12)] p172_0h p172_0 0 1 = true := by decide +kernel
theorem p172_0_runs : codes false 109 0 p172_0 = true := by decide +kernel
theorem p172_0_hard : hardAll 12 false 109 0 p172_0h = true := by decide +kernel

/-- The exponent field 172, part 1. -/
def p172_1 : Marks := [
    ([],
      [(2191499, 1486453953, 30), (2327103, 1486587143, 28), (2548915, 1486805120, 25), (2983705, 1487232798, 18), (3786763, 1488024071, 6)])]

def p172_1h : List Nat := []

theorem p172_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 511, byPair 0 30 0⟩ 5 109 21 16 16 [(0, 16), (0, 14), (0, 13), (0, 12)] p172_1h p172_1 1 2 = true := by decide +kernel
theorem p172_1_runs : codes false 109 0 p172_1 = true := by decide +kernel
theorem p172_1_hard : hardAll 12 false 109 0 p172_1h = true := by decide +kernel

/-- The exponent field 172, part 2. -/
def p172_2 : Marks := [
    ([],
      [(4431337, 1488660390, 28), (4440840, 1488669780, 28), (4502048, 1488730258, 27), (4771964, 1488997067, 23), (4834859, 1489059263, 22),
      (4986037, 1489208799, 19), (5004325, 1489226892, 19), (5445075, 1489663176, 12), (5865403, 1490079654, 6), (5911797, 1490125647, 5),
      (6039676, 1490252445, 3), (6174954, 1490386618, 1)])]

def p172_2h : List Nat := []

theorem p172_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 511, byPair 0 30 0⟩ 5 109 21 16 16 [(0, 16), (0, 14), (0, 13), (0, 12)] p172_2h p172_2 2 3 = true := by decide +kernel
theorem p172_2_runs : codes false 109 0 p172_2 = true := by decide +kernel
theorem p172_2_hard : hardAll 12 false 109 0 p172_2h = true := by decide +kernel

/-- The exponent field 172, part 3. -/
def p172_3 : Marks := [
    ([],
      [(7674141, 1491876110, 10), (7721754, 1491923489, 10), (7901753, 1492102643, 7), (7908176, 1492109037, 7), (8149615, 1492349444, 3),
      (8159020, 1492358810, 3)])]

def p172_3h : List Nat := []

theorem p172_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 511, byPair 0 30 0⟩ 5 109 21 16 16 [(0, 16), (0, 14), (0, 13), (0, 12)] p172_3h p172_3 3 4 = true := by decide +kernel
theorem p172_3_runs : codes false 109 0 p172_3 = true := by decide +kernel
theorem p172_3_hard : hardAll 12 false 109 0 p172_3h = true := by decide +kernel

/-- The exponent field 173, part 0. -/
def p173_0 : Marks := [
    ([(28, (.cols (.cols .cell .cell) .cell)), (31, (.cols .cell .cell))],
      [(45204, 1492677612, 31), (73002, 1492733020, 30), (108847, 1492804476, 30), (120653, 1492828014, 30), (328188, 1493207078, 26),
      (469617, 1493348202, 24), (718211, 1493596433, 21), (803867, 1493682012, 19), (1475570, 1494353966, 9), (1523042, 1494401511, 8),
      (1921291, 1494800649, 2), (1967286, 1494846779, 1), (1978288, 1494857813, 1), (2035350, 1494915052, 0)])]

def p173_0h : List Nat := []

theorem p173_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 512, byPair 0 30 0⟩ 5 110 21 16 16 [(0, 16), (0, 15), (0, 14)] p173_0h p173_0 0 1 = true := by decide +kernel
theorem p173_0_runs : codes false 110 0 p173_0 = true := by decide +kernel
theorem p173_0_hard : hardAll 12 false 110 0 p173_0h = true := by decide +kernel

/-- The exponent field 173, part 1. -/
def p173_1 : Marks := [
    ([],
      [(3062003, 1495946508, 17), (3484552, 1496371885, 10), (3841151, 1496731237, 5), (3993175, 1496884534, 3)])]

def p173_1h : List Nat := []

theorem p173_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 512, byPair 0 30 0⟩ 5 110 21 16 16 [(0, 16), (0, 15), (0, 14)] p173_1h p173_1 1 2 = true := by decide +kernel
theorem p173_1_runs : codes false 110 0 p173_1 = true := by decide +kernel
theorem p173_1_hard : hardAll 12 false 110 0 p173_1h = true := by decide +kernel

/-- The exponent field 173, part 2. -/
def p173_2 : Marks := [
    ([],
      [(4220921, 1497114296, 31), (4385815, 1497280730, 29), (5186909, 1498090237, 16), (5353665, 1498258934, 14), (5929301, 1498841748, 5),
      (6126439, 1499041512, 2)])]

def p173_2h : List Nat := []

theorem p173_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 512, byPair 0 30 0⟩ 5 110 21 16 16 [(0, 16), (0, 15), (0, 14)] p173_2h p173_2 2 3 = true := by decide +kernel
theorem p173_2_runs : codes false 110 0 p173_2 = true := by decide +kernel
theorem p173_2_hard : hardAll 12 false 110 0 p173_2h = true := by decide +kernel

/-- The exponent field 173, part 3. -/
def p173_3 : Marks := [
    ([],
      [(6611691, 1499533581, 27), (6752906, 1499676873, 24), (7082296, 1500011268, 19), (7151478, 1500081529, 18), (7544489, 1500480851, 12),
      (7565561, 1500502270, 12), (8288158, 1501237285, 1)])]

def p173_3h : List Nat := []

theorem p173_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 512, byPair 0 30 0⟩ 5 110 21 16 16 [(0, 16), (0, 15), (0, 14)] p173_3h p173_3 3 4 = true := by decide +kernel
theorem p173_3_runs : codes false 110 0 p173_3 = true := by decide +kernel
theorem p173_3_hard : hardAll 12 false 110 0 p173_3h = true := by decide +kernel

/-- The exponent field 174, part 0. -/
def p174_0 : Marks := [
    ([],
      [(40125, 1501421244, 31), (100087, 1501543365, 30), (255669, 1501710592, 28), (257090, 1501712041, 28), (479694, 1501938964, 24),
      (611060, 1502072960, 22), (1098389, 1502570567, 15), (1796628, 1503284884, 4), (1816293, 1503305024, 4)])]

def p174_0h : List Nat := []

theorem p174_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 514, byPair 0 30 0⟩ 5 111 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12), (0, 11), (0, 10), (0, 9)] p174_0h p174_0 0 1 = true := by decide +kernel
theorem p174_0_runs : codes false 111 0 p174_0 = true := by decide +kernel
theorem p174_0_hard : hardAll 12 false 111 0 p174_0h = true := by decide +kernel

/-- The exponent field 174, part 1. -/
def p174_1 : Marks := [
    ([],
      [(2448022, 1503952631, 26), (2614558, 1504123547, 24), (2809054, 1504323258, 21), (3001031, 1504520485, 18), (3184151, 1504708709, 15),
      (3305971, 1504833973, 13), (3813540, 1505356318, 5), (4170648, 1505724220, 0)])]

def p174_1h : List Nat := []

theorem p174_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 514, byPair 0 30 0⟩ 5 111 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12), (0, 11), (0, 10), (0, 9)] p174_1h p174_1 1 2 = true := by decide +kernel
theorem p174_1_runs : codes false 111 0 p174_1 = true := by decide +kernel
theorem p174_1_hard : hardAll 12 false 111 0 p174_1h = true := by decide +kernel

/-- The exponent field 174, part 2. -/
def p174_2 : Marks := [
    ([],
      [(4422910, 1505984297, 28), (4519025, 1506083431, 27), (4610751, 1506178060, 25), (4654084, 1506222770, 24), (5588938, 1507188425, 10),
      (5602514, 1507202463, 10), (5825327, 1507432917, 7), (5826514, 1507434145, 7), (5858847, 1507467595, 6), (5939219, 1507550756, 5),
      (5984342, 1507597452, 4)])]

def p174_2h : List Nat := []

theorem p174_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 514, byPair 0 30 0⟩ 5 111 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12), (0, 11), (0, 10), (0, 9)] p174_2h p174_2 2 3 = true := by decide +kernel
theorem p174_2_runs : codes false 111 0 p174_2 = true := by decide +kernel
theorem p174_2_hard : hardAll 12 false 111 0 p174_2h = true := by decide +kernel

/-- The exponent field 174, part 3. -/
def p174_3 : Marks := [
    ([(3, (.cols .cell (.cols .cell (.cols .cell (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell)))))],
      [(6400973, 1508028804, 30), (6742577, 1508382754, 25), (7411687, 1509076738, 14), (7601156, 1509273413, 12), (7766816, 1509445431, 9),
      (7828241, 1509509227, 8)])]

def p174_3h : List Nat := []

theorem p174_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 514, byPair 0 30 0⟩ 5 111 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12), (0, 11), (0, 10), (0, 9)] p174_3h p174_3 3 4 = true := by decide +kernel
theorem p174_3_runs : codes false 111 0 p174_3 = true := by decide +kernel
theorem p174_3_hard : hardAll 12 false 111 0 p174_3h = true := by decide +kernel

end AsIf.Lgamma
