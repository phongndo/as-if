import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf`: positive inputs. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 187, part 0. -/
def p187_0 : Marks := [
    ([],
      [(124096, 1613025557, 30), (686132, 1613756832, 21), (702009, 1613777506, 21), (752646, 1613843448, 20), (1166413, 1614382600, 14),
      (1419857, 1614713125, 10), (1426168, 1614721357, 10), (1448959, 1614751091, 9)])]

def p187_0h : List Nat := []

theorem p187_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 527, byPair 0 30 0⟩ 5 124 21 16 16 [(0, 16)] p187_0h p187_0 0 1 = true := by decide +kernel
theorem p187_0_runs : codes false 124 0 p187_0 = true := by decide +kernel
theorem p187_0_hard : hardAll 12 false 124 0 p187_0h = true := by decide +kernel

/-- The exponent field 187, part 1. -/
def p187_1 : Marks := [
    ([],
      [(2652237, 1616323135, 23), (3299808, 1617170892, 13), (3374886, 1617269254, 12), (3563486, 1617516407, 9), (4179717, 1618324598, 0)])]

def p187_1h : List Nat := []

theorem p187_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 527, byPair 0 30 0⟩ 5 124 21 16 16 [(0, 16)] p187_1h p187_1 1 2 = true := by decide +kernel
theorem p187_1_runs : codes false 124 0 p187_1 = true := by decide +kernel
theorem p187_1_hard : hardAll 12 false 124 0 p187_1h = true := by decide +kernel

/-- The exponent field 187, part 2. -/
def p187_2 : Marks := [
    ([],
      [(4194363, 1618343819, 31), (4321146, 1618510218, 30), (4360080, 1618561327, 29), (4837741, 1619094994, 22), (6186092, 1619981819, 1)])]

def p187_2h : List Nat := [4820179]

theorem p187_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 527, byPair 0 30 0⟩ 5 124 21 16 16 [(0, 16)] p187_2h p187_2 2 3 = true := by decide +kernel
theorem p187_2_runs : codes false 124 0 p187_2 = true := by decide +kernel
theorem p187_2_hard : hardAll 12 false 124 0 p187_2h = true := by decide +kernel

/-- The exponent field 187, part 3. -/
def p187_3 : Marks := [
    ([],
      [(6384266, 1620112329, 30), (6745156, 1620350104, 25), (6798575, 1620385311, 24), (7314590, 1620725551, 16), (7472254, 1620829563, 13),
      (7842236, 1621073736, 8), (8014345, 1621187366, 5), (8207328, 1621314810, 2)])]

def p187_3h : List Nat := []

theorem p187_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 527, byPair 0 30 0⟩ 5 124 21 16 16 [(0, 16)] p187_3h p187_3 3 4 = true := by decide +kernel
theorem p187_3_runs : codes false 124 0 p187_3 = true := by decide +kernel
theorem p187_3_hard : hardAll 12 false 124 0 p187_3h = true := by decide +kernel

/-- The exponent field 188, part 0. -/
def p188_0 : Marks := [
    ([(24, (.cols .cell .cell))],
      [(20976, 1621462275, 31), (90922, 1621554711, 30), (544131, 1622154065, 23), (630775, 1622268733, 22), (668440, 1622318588, 21),
      (887523, 1622608672, 18), (897943, 1622622473, 18), (970442, 1622718506, 17), (1049555, 1622823319, 15), (1073537, 1622855097, 15),
      (1262771, 1623105904, 12), (1437542, 1623337646, 10), (1611927, 1623568974, 7), (1708020, 1623696484, 5), (1740763, 1623739940, 5),
      (1890329, 1623938479, 3), (2089589, 1624203089, 0)])]

def p188_0h : List Nat := []

theorem p188_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 528, byPair 0 30 0⟩ 5 125 21 16 16 [(0, 16), (0, 15)] p188_0h p188_0 0 1 = true := by decide +kernel
theorem p188_0_runs : codes false 125 0 p188_0 = true := by decide +kernel
theorem p188_0_hard : hardAll 12 false 125 0 p188_0h = true := by decide +kernel

/-- The exponent field 188, part 1. -/
def p188_1 : Marks := [
    ([],
      [(2185638, 1624330681, 30), (2210061, 1624363129, 30), (2536804, 1624797401, 25), (2645489, 1624941923, 23), (3224462, 1625712353, 14),
      (3229325, 1625718827, 14), (3281756, 1625788642, 13), (3364631, 1625899011, 12), (3459478, 1626025344, 11), (3990470, 1626733046, 3),
      (4017456, 1626769033, 2), (4136974, 1626928432, 0)])]

def p188_1h : List Nat := []

theorem p188_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 528, byPair 0 30 0⟩ 5 125 21 16 16 [(0, 16), (0, 15)] p188_1h p188_1 1 2 = true := by decide +kernel
theorem p188_1_runs : codes false 125 0 p188_1 = true := by decide +kernel
theorem p188_1_hard : hardAll 12 false 125 0 p188_1h = true := by decide +kernel

/-- The exponent field 188, part 2. -/
def p188_2 : Marks := [
    ([],
      [(4212462, 1627029128, 31), (4266336, 1627101001, 30), (4415930, 1627300611, 28), (4460236, 1627359741, 27), (4504111, 1627404126, 27),
      (4861909, 1627642987, 21), (5013379, 1627744152, 19), (5452071, 1628037300, 12), (5706660, 1628207524, 8), (6001042, 1628404443, 4)])]

def p188_2h : List Nat := []

theorem p188_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 528, byPair 0 30 0⟩ 5 125 21 16 16 [(0, 16), (0, 15)] p188_2h p188_2 2 3 = true := by decide +kernel
theorem p188_2_runs : codes false 125 0 p188_2 = true := by decide +kernel
theorem p188_2_hard : hardAll 12 false 125 0 p188_2h = true := by decide +kernel

/-- The exponent field 188, part 3. -/
def p188_3 : Marks := [
    ([],
      [(6659597, 1628845306, 26), (6969841, 1629053154, 21), (7076899, 1629124899, 20), (7113261, 1629149271, 19), (7372184, 1629322847, 15)])]

def p188_3h : List Nat := []

theorem p188_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 528, byPair 0 30 0⟩ 5 125 21 16 16 [(0, 16), (0, 15)] p188_3h p188_3 3 4 = true := by decide +kernel
theorem p188_3_runs : codes false 125 0 p188_3 = true := by decide +kernel
theorem p188_3_hard : hardAll 12 false 125 0 p188_3h = true := by decide +kernel

/-- The exponent field 189, part 0. -/
def p189_0 : Marks := [
    ([],
      [(38133, 1630056086, 31), (193261, 1630264485, 29), (356599, 1630484007, 26), (551043, 1630745460, 23), (939773, 1631268548, 17),
      (1089193, 1631469748, 15), (1448039, 1631953246, 9), (1625560, 1632192585, 7), (1652417, 1632228803, 6), (1686271, 1632274460, 6),
      (1928661, 1632601461, 2)])]

def p189_0h : List Nat := []

theorem p189_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 529, byPair 0 30 0⟩ 5 126 21 16 16 [(0, 16)] p189_0h p189_0 0 1 = true := by decide +kernel
theorem p189_0_runs : codes false 126 0 p189_0 = true := by decide +kernel
theorem p189_0_hard : hardAll 12 false 126 0 p189_0h = true := by decide +kernel

/-- The exponent field 189, part 1. -/
def p189_1 : Marks := [
    ([],
      [(2230137, 1633008422, 29), (2283576, 1633080586, 29), (2570573, 1633468295, 24), (2684594, 1633622392, 23), (2909855, 1633926937, 19),
      (3045525, 1634110426, 17), (3046957, 1634112363, 17), (3256208, 1634395468, 14), (3305519, 1634462200, 13), (3525897, 1634760514, 10),
      (3599774, 1634860546, 9)])]

def p189_1h : List Nat := []

theorem p189_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 529, byPair 0 30 0⟩ 5 126 21 16 16 [(0, 16)] p189_1h p189_1 1 2 = true := by decide +kernel
theorem p189_1_runs : codes false 126 0 p189_1 = true := by decide +kernel
theorem p189_1_hard : hardAll 12 false 126 0 p189_1h = true := by decide +kernel

/-- The exponent field 189, part 2. -/
def p189_2 : Marks := [
    ([],
      [(4216865, 1635696656, 31), (5129733, 1636356899, 17), (5897568, 1636878550, 6), (5987802, 1636939895, 4)])]

def p189_2h : List Nat := []

theorem p189_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 529, byPair 0 30 0⟩ 5 126 21 16 16 [(0, 16)] p189_2h p189_2 2 3 = true := by decide +kernel
theorem p189_2_runs : codes false 126 0 p189_2 = true := by decide +kernel
theorem p189_2_hard : hardAll 12 false 126 0 p189_2h = true := by decide +kernel

/-- The exponent field 189, part 3. -/
def p189_3 : Marks := [
    ([],
      [(6483262, 1637276893, 29), (7586801, 1638028402, 12), (8073186, 1638360013, 4), (8256345, 1638484947, 2), (8258642, 1638486514, 1),
      (8284681, 1638504277, 1)])]

def p189_3h : List Nat := []

theorem p189_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 529, byPair 0 30 0⟩ 5 126 21 16 16 [(0, 16)] p189_3h p189_3 3 4 = true := by decide +kernel
theorem p189_3_runs : codes false 126 0 p189_3 = true := by decide +kernel
theorem p189_3_hard : hardAll 12 false 126 0 p189_3h = true := by decide +kernel

end AsIf.Lgamma
