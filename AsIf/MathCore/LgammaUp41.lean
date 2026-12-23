import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf`: positive inputs. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 160, part 0. -/
def p160_0 : Marks := [
    ([],
      [(114340, 1378974815, 30), (358783, 1379324700, 26), (379132, 1379353846, 26), (726923, 1379852440, 20), (774218, 1379920307, 20),
      (872058, 1380060752, 18), (1016144, 1380267700, 16), (1614939, 1381129193, 7), (1722007, 1381283473, 5), (1751936, 1381326613, 5),
      (2043682, 1381747415, 0)])]

def p160_0h : List Nat := []

theorem p160_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 499, byPair 0 30 0⟩ 5 97 21 16 16 [(0, 16)] p160_0h p160_0 0 1 = true := by decide +kernel
theorem p160_0_runs : codes false 97 0 p160_0 = true := by decide +kernel
theorem p160_0_hard : hardAll 12 false 97 0 p160_0h = true := by decide +kernel

/-- The exponent field 160, part 1. -/
def p160_1 : Marks := [
    ([],
      [(2201347, 1381975038, 30), (2657832, 1382634891, 23), (2794383, 1382832508, 21), (2831000, 1382885519, 20), (3284755, 1383543026, 13),
      (3367596, 1383663187, 12), (3860411, 1384249537, 5)])]

def p160_1h : List Nat := []

theorem p160_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 499, byPair 0 30 0⟩ 5 97 21 16 16 [(0, 16)] p160_1h p160_1 1 2 = true := by decide +kernel
theorem p160_1_runs : codes false 97 0 p160_1 = true := by decide +kernel
theorem p160_1_hard : hardAll 12 false 97 0 p160_1h = true := by decide +kernel

/-- The exponent field 160, part 2. -/
def p160_2 : Marks := [
    ([],
      [(4498789, 1384713919, 27), (4945754, 1385039649, 20), (5075209, 1385134079, 18), (6047551, 1385844565, 3), (6135459, 1385908902, 2)])]

def p160_2h : List Nat := []

theorem p160_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 499, byPair 0 30 0⟩ 5 97 21 16 16 [(0, 16)] p160_2h p160_2 2 3 = true := by decide +kernel
theorem p160_2_runs : codes false 97 0 p160_2 = true := by decide +kernel
theorem p160_2_hard : hardAll 12 false 97 0 p160_2h = true := by decide +kernel

/-- The exponent field 160, part 3. -/
def p160_3 : Marks := [
    ([],
      [(6612905, 1386258618, 27), (7001303, 1386543459, 21), (7185759, 1386678841, 18), (7700043, 1387056663, 10), (7965028, 1387251537, 6)])]

def p160_3h : List Nat := []

theorem p160_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 499, byPair 0 30 0⟩ 5 97 21 16 16 [(0, 16)] p160_3h p160_3 3 4 = true := by decide +kernel
theorem p160_3_runs : codes false 97 0 p160_3 = true := by decide +kernel
theorem p160_3_hard : hardAll 12 false 97 0 p160_3h = true := by decide +kernel

/-- The exponent field 161, part 0. -/
def p161_0 : Marks := [
    ([(4, (.cols .cell .cell))],
      [(137268, 1387765579, 29), (282256, 1387979361, 27), (545555, 1388367976, 23), (761835, 1388687556, 20), (802223, 1388747270, 19),
      (853117, 1388822534, 18), (1044184, 1389105242, 16), (1049206, 1389112677, 15), (1117175, 1389213307, 14), (1269796, 1389439376, 12),
      (1288899, 1389467684, 12), (1403651, 1389637773, 10), (1466146, 1389730442, 9), (1573957, 1389890362, 7), (1789878, 1390210867, 4),
      (2046365, 1390591957, 0)])]

def p161_0h : List Nat := []

theorem p161_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 500, byPair 0 30 0⟩ 5 98 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12)] p161_0h p161_0 0 1 = true := by decide +kernel
theorem p161_0_runs : codes false 98 0 p161_0 = true := by decide +kernel
theorem p161_0_hard : hardAll 12 false 98 0 p161_0h = true := by decide +kernel

/-- The exponent field 161, part 1. -/
def p161_1 : Marks := [
    ([(14, (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))))],
      [(2175132, 1390783428, 30), (2235414, 1390873100, 29), (2332523, 1391017597, 28), (2361162, 1391060221, 27), (2449074, 1391191096, 26),
      (2602235, 1391419211, 24), (3068249, 1392114099, 17), (3155618, 1392244512, 15), (3966527, 1392982890, 3), (4051497, 1393046505, 2)])]

def p161_1h : List Nat := []

theorem p161_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 500, byPair 0 30 0⟩ 5 98 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12)] p161_1h p161_1 1 2 = true := by decide +kernel
theorem p161_1_runs : codes false 98 0 p161_1 = true := by decide +kernel
theorem p161_1_hard : hardAll 12 false 98 0 p161_1h = true := by decide +kernel

/-- The exponent field 161, part 2. -/
def p161_2 : Marks := [
    ([],
      [(4217100, 1393170540, 31), (4753414, 1393572697, 23), (4885207, 1393671627, 21), (5088821, 1393824551, 18), (5623047, 1394226234, 10),
      (5756586, 1394326742, 8), (6070478, 1394563147, 3)])]

def p161_2h : List Nat := []

theorem p161_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 500, byPair 0 30 0⟩ 5 98 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12)] p161_2h p161_2 2 3 = true := by decide +kernel
theorem p161_2_runs : codes false 98 0 p161_2 = true := by decide +kernel
theorem p161_2_hard : hardAll 12 false 98 0 p161_2h = true := by decide +kernel

/-- The exponent field 161, part 3. -/
def p161_3 : Marks := [
    ([],
      [(6904941, 1395192640, 22), (7227319, 1395436217, 17), (7471951, 1395621190, 13), (8253580, 1396212987, 2)])]

def p161_3h : List Nat := []

theorem p161_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 500, byPair 0 30 0⟩ 5 98 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12)] p161_3h p161_3 3 4 = true := by decide +kernel
theorem p161_3_runs : codes false 98 0 p161_3 = true := by decide +kernel
theorem p161_3_hard : hardAll 12 false 98 0 p161_3h = true := by decide +kernel

/-- The exponent field 162, part 0. -/
def p162_0 : Marks := [
    ([],
      [(135129, 1396520296, 29), (216359, 1396643568, 28), (341687, 1396833853, 26), (384710, 1396899201, 26), (405092, 1396930164, 25),
      (583327, 1397201052, 23), (609480, 1397240820, 22), (815492, 1397554236, 19), (945399, 1397752020, 17), (979027, 1397803236, 17),
      (1033972, 1397886937, 16), (1280652, 1398262960, 12), (1511792, 1398615651, 8), (1630032, 1398796202, 7), (1714839, 1398925756, 5)])]

def p162_0h : List Nat := []

theorem p162_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 501, byPair 0 30 0⟩ 5 99 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p162_0h p162_0 0 1 = true := by decide +kernel
theorem p162_0_runs : codes false 99 0 p162_0 = true := by decide +kernel
theorem p162_0_hard : hardAll 12 false 99 0 p162_0h = true := by decide +kernel

/-- The exponent field 162, part 1. -/
def p162_1 : Marks := [
    ([(18, (.cols (.cols (.cols .cell .cell) .cell) .cell)), (19, (.cols .cell .cell))],
      [(2921358, 1400773511, 19), (3007053, 1400901301, 18), (3700539, 1401434340, 7), (3841422, 1401542782, 5)])]

def p162_1h : List Nat := [2585921]

theorem p162_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 501, byPair 0 30 0⟩ 5 99 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p162_1h p162_1 1 2 = true := by decide +kernel
theorem p162_1_runs : codes false 99 0 p162_1 = true := by decide +kernel
theorem p162_1_hard : hardAll 12 false 99 0 p162_1h = true := by decide +kernel

/-- The exponent field 162, part 2. -/
def p162_2 : Marks := [
    ([],
      [(4364441, 1401945805, 29), (4385398, 1401961968, 29), (5408862, 1402752584, 13), (5894462, 1403128547, 6), (6166633, 1403339495, 1)])]

def p162_2h : List Nat := [4801426]

theorem p162_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 501, byPair 0 30 0⟩ 5 99 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p162_2h p162_2 2 3 = true := by decide +kernel
theorem p162_2_runs : codes false 99 0 p162_2 = true := by decide +kernel
theorem p162_2_hard : hardAll 12 false 99 0 p162_2h = true := by decide +kernel

/-- The exponent field 162, part 3. -/
def p162_3 : Marks := [
    ([],
      [(6456385, 1403564245, 29), (6971573, 1403964290, 21), (7141869, 1404096644, 19), (7288375, 1404210556, 16), (7937934, 1404716115, 6),
      (7977930, 1404747271, 6), (8022014, 1404781615, 5), (8292577, 1404992480, 1)])]

def p162_3h : List Nat := []

theorem p162_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 501, byPair 0 30 0⟩ 5 99 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p162_3h p162_3 3 4 = true := by decide +kernel
theorem p162_3_runs : codes false 99 0 p162_3 = true := by decide +kernel
theorem p162_3_hard : hardAll 12 false 99 0 p162_3h = true := by decide +kernel

end AsIf.Lgamma
