import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf`: positive inputs. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 157, part 0. -/
def p157_0 : Marks := [
    ([(3, (.cols .cell .cell))],
      [(139542, 1352736682, 29), (526151, 1353240078, 23), (585408, 1353317329, 23), (700091, 1353466905, 21), (857961, 1353672958, 18),
      (1191163, 1354108402, 13), (1469306, 1354472450, 9), (1580825, 1354618549, 7), (1892877, 1355027777, 3), (1914536, 1355056204, 2),
      (1914744, 1355056477, 2), (1939925, 1355089529, 2)])]

def p157_0h : List Nat := []

theorem p157_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 496, byPair 0 30 0⟩ 5 94 21 16 16 [(0, 16), (0, 15)] p157_0h p157_0 0 1 = true := by decide +kernel
theorem p157_0_runs : codes false 94 0 p157_0 = true := by decide +kernel
theorem p157_0_hard : hardAll 12 false 94 0 p157_0h = true := by decide +kernel

/-- The exponent field 157, part 1. -/
def p157_1 : Marks := [
    ([],
      [(2186481, 1355413353, 30), (2207812, 1355441387, 30), (2344111, 1355620572, 28), (2987007, 1356467194, 18), (3025477, 1356517928, 17),
      (3158612, 1356693569, 15), (3384829, 1356992227, 12), (3481278, 1357119645, 10), (3753459, 1357479485, 6), (3904024, 1357678704, 4)])]

def p157_1h : List Nat := []

theorem p157_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 496, byPair 0 30 0⟩ 5 94 21 16 16 [(0, 16), (0, 15)] p157_1h p157_1 1 2 = true := by decide +kernel
theorem p157_1_runs : codes false 94 0 p157_1 = true := by decide +kernel
theorem p157_1_hard : hardAll 12 false 94 0 p157_1h = true := by decide +kernel

/-- The exponent field 157, part 2. -/
def p157_2 : Marks := [
    ([(21, (.cols .cell .cell))],
      [(4233069, 1358114480, 31), (4475998, 1358436551, 27), (4722860, 1358764129, 23), (4723727, 1358765281, 23), (5503211, 1359378007, 12),
      (5566087, 1359419862, 11)])]

def p157_2h : List Nat := []

theorem p157_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 496, byPair 0 30 0⟩ 5 94 21 16 16 [(0, 16), (0, 15)] p157_2h p157_2 2 3 = true := by decide +kernel
theorem p157_2_runs : codes false 94 0 p157_2 = true := by decide +kernel
theorem p157_2_hard : hardAll 12 false 94 0 p157_2h = true := by decide +kernel

/-- The exponent field 157, part 3. -/
def p157_3 : Marks := [
    ([(11, (.cols .cell .cell))],
      [(7153565, 1360479413, 18), (7332415, 1360599113, 16), (8233951, 1361203444, 2)])]

def p157_3h : List Nat := []

theorem p157_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 496, byPair 0 30 0⟩ 5 94 21 16 16 [(0, 16), (0, 15)] p157_3h p157_3 3 4 = true := by decide +kernel
theorem p157_3_runs : codes false 94 0 p157_3 = true := by decide +kernel
theorem p157_3_hard : hardAll 12 false 94 0 p157_3h = true := by decide +kernel

/-- The exponent field 158, part 0. -/
def p158_0 : Marks := [
    ([(5, (.cols .cell .cell))],
      [(155856, 1361516671, 29), (387614, 1361828377, 26), (507673, 1361990003, 24), (637607, 1362165037, 22), (684088, 1362227680, 21),
      (968855, 1362611786, 17), (971808, 1362615772, 17), (1326087, 1363094401, 11), (1385638, 1363174934, 10), (1401331, 1363196159, 10),
      (1463509, 1363280275, 9), (1549522, 1363396677, 8), (1662584, 1363549753, 6), (1836983, 1363786032, 3), (1958652, 1363950981, 2)])]

def p158_0h : List Nat := []

theorem p158_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 497, byPair 0 30 0⟩ 5 95 21 16 16 [(0, 16), (0, 15)] p158_0h p158_0 0 1 = true := by decide +kernel
theorem p158_0_runs : codes false 95 0 p158_0 = true := by decide +kernel
theorem p158_0_hard : hardAll 12 false 95 0 p158_0h = true := by decide +kernel

/-- The exponent field 158, part 1. -/
def p158_1 : Marks := [
    ([],
      [(2458164, 1364629104, 26), (2645301, 1364883530, 23), (2799994, 1365093997, 21), (2967455, 1365321984, 18), (3447440, 1365976302, 11),
      (3509784, 1366061381, 10), (3779593, 1366429811, 6), (3878378, 1366564797, 4), (4019798, 1366758131, 2), (4022612, 1366761978, 2),
      (4191605, 1366993140, 0)])]

def p158_1h : List Nat := []

theorem p158_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 497, byPair 0 30 0⟩ 5 95 21 16 16 [(0, 16), (0, 15)] p158_1h p158_1 1 2 = true := by decide +kernel
theorem p158_1_runs : codes false 95 0 p158_1 = true := by decide +kernel
theorem p158_1_hard : hardAll 12 false 95 0 p158_1h = true := by decide +kernel

/-- The exponent field 158, part 2. -/
def p158_2 : Marks := [
    ([(28, (.cols .cell .cell))],
      [(4386541, 1367259965, 29), (4557972, 1367418937, 26), (4560166, 1367420441, 26), (5288218, 1367919823, 15), (5301097, 1367928667, 15),
      (5872389, 1368321393, 6)])]

def p158_2h : List Nat := []

theorem p158_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 497, byPair 0 30 0⟩ 5 95 21 16 16 [(0, 16), (0, 15)] p158_2h p158_2 2 3 = true := by decide +kernel
theorem p158_2_runs : codes false 95 0 p158_2 = true := by decide +kernel
theorem p158_2_hard : hardAll 12 false 95 0 p158_2h = true := by decide +kernel

/-- The exponent field 158, part 3. -/
def p158_3 : Marks := [
    ([],
      [(6337021, 1368641327, 31), (6409570, 1368691323, 30), (6523381, 1368769778, 28), (6668485, 1368869845, 26), (6689432, 1368884293, 25),
      (7200696, 1369237236, 18), (7737454, 1369608342, 9)])]

def p158_3h : List Nat := []

theorem p158_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 497, byPair 0 30 0⟩ 5 95 21 16 16 [(0, 16), (0, 15)] p158_3h p158_3 3 4 = true := by decide +kernel
theorem p158_3_runs : codes false 95 0 p158_3 = true := by decide +kernel
theorem p158_3_hard : hardAll 12 false 95 0 p158_3h = true := by decide +kernel

/-- The exponent field 159, part 0. -/
def p159_0 : Marks := [
    ([],
      [(75733, 1370164297, 30), (150075, 1370267419, 29), (203468, 1370341507, 28), (246046, 1370400603, 28), (430659, 1370656987, 25),
      (457949, 1370694907, 25), (630392, 1370934642, 22), (681842, 1371006209, 21), (1012669, 1371466820, 16), (1330800, 1371910443, 11),
      (1395333, 1372000512, 10), (1670786, 1372385260, 6), (1738107, 1372479365, 5), (2003123, 1372850088, 1), (2022921, 1372877800, 1)])]

def p159_0h : List Nat := []

theorem p159_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 498, byPair 0 30 0⟩ 5 96 21 16 16 [(0, 16), (0, 15)] p159_0h p159_0 0 1 = true := by decide +kernel
theorem p159_0_runs : codes false 96 0 p159_0 = true := by decide +kernel
theorem p159_0_hard : hardAll 12 false 96 0 p159_0h = true := by decide +kernel

/-- The exponent field 159, part 1. -/
def p159_1 : Marks := [
    ([(3, (.cols .cell .cell))],
      [(2414690, 1373426653, 27), (2500535, 1373547037, 25), (2570922, 1373645777, 24), (2636928, 1373738396, 23), (2647084, 1373752648, 23),
      (3055433, 1374326206, 17), (3149646, 1374458666, 15), (3170521, 1374488023, 15), (3712047, 1375250368, 7), (3767908, 1375329096, 6),
      (3869072, 1375471711, 4), (4100545, 1375764967, 1), (4149435, 1375799466, 0)])]

def p159_1h : List Nat := []

theorem p159_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 498, byPair 0 30 0⟩ 5 96 21 16 16 [(0, 16), (0, 15)] p159_1h p159_1 1 2 = true := by decide +kernel
theorem p159_1_runs : codes false 96 0 p159_1 = true := by decide +kernel
theorem p159_1_hard : hardAll 12 false 96 0 p159_1h = true := by decide +kernel

/-- The exponent field 159, part 2. -/
def p159_2 : Marks := [
    ([],
      [(5038378, 1376427761, 19), (5259785, 1376584540, 15), (5378997, 1376669001, 13), (6201034, 1377252273, 1)])]

def p159_2h : List Nat := []

theorem p159_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 498, byPair 0 30 0⟩ 5 96 21 16 16 [(0, 16), (0, 15)] p159_2h p159_2 2 3 = true := by decide +kernel
theorem p159_2_runs : codes false 96 0 p159_2 = true := by decide +kernel
theorem p159_2_hard : hardAll 12 false 96 0 p159_2h = true := by decide +kernel

/-- The exponent field 159, part 3. -/
def p159_3 : Marks := [
    ([],
      [(6384503, 1377382654, 30), (6607458, 1377541189, 27), (6634319, 1377560297, 26), (7050596, 1377856597, 20), (7131216, 1377914021, 19),
      (7234126, 1377987342, 17), (7762147, 1378363876, 9), (8211361, 1378684637, 2), (8353752, 1378786390, 0)])]

def p159_3h : List Nat := [7000068]

theorem p159_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 498, byPair 0 30 0⟩ 5 96 21 16 16 [(0, 16), (0, 15)] p159_3h p159_3 3 4 = true := by decide +kernel
theorem p159_3_runs : codes false 96 0 p159_3 = true := by decide +kernel
theorem p159_3_hard : hardAll 12 false 96 0 p159_3h = true := by decide +kernel

end AsIf.Lgamma
