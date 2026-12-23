import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf`: positive inputs. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 163, part 0. -/
def p163_0 : Marks := [
    ([],
      [(54372, 1405152164, 31), (197534, 1405375569, 28), (215308, 1405403316, 28), (707515, 1406172596, 21), (728708, 1406205757, 20),
      (738828, 1406221593, 20), (1298191, 1407097966, 12), (1613700, 1407593184, 7), (1701982, 1407731862, 6), (1948628, 1408119560, 2)])]

def p163_0h : List Nat := []

theorem p163_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 502, byPair 0 30 0⟩ 5 100 21 16 16 [(0, 16), (0, 15)] p163_0h p163_0 0 1 = true := by decide +kernel
theorem p163_0_runs : codes false 100 0 p163_0 = true := by decide +kernel
theorem p163_0_hard : hardAll 12 false 100 0 p163_0h = true := by decide +kernel

/-- The exponent field 163, part 1. -/
def p163_1 : Marks := [
    ([(22, (.cols .cell .cell))],
      [(2600934, 1409146660, 24), (2934074, 1409479149, 19), (3281885, 1409753795, 13), (3495270, 1409922452, 10), (3605993, 1410010015, 8),
      (3745363, 1410120276, 6), (3906160, 1410247553, 4), (3959855, 1410290069, 3)])]

def p163_1h : List Nat := []

theorem p163_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 502, byPair 0 30 0⟩ 5 100 21 16 16 [(0, 16), (0, 15)] p163_1h p163_1 1 2 = true := by decide +kernel
theorem p163_1_runs : codes false 100 0 p163_1 = true := by decide +kernel
theorem p163_1_hard : hardAll 12 false 100 0 p163_1h = true := by decide +kernel

/-- The exponent field 163, part 2. -/
def p163_2 : Marks := [
    ([],
      [(4251793, 1410521354, 31), (4702477, 1410878815, 24), (5013442, 1411125743, 19), (5683503, 1411658576, 9), (5741612, 1411704831, 8)])]

def p163_2h : List Nat := []

theorem p163_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 502, byPair 0 30 0⟩ 5 100 21 16 16 [(0, 16), (0, 15)] p163_2h p163_2 2 3 = true := by decide +kernel
theorem p163_2_runs : codes false 100 0 p163_2 = true := by decide +kernel
theorem p163_2_hard : hardAll 12 false 100 0 p163_2h = true := by decide +kernel

/-- The exponent field 163, part 3. -/
def p163_3 : Marks := [
    ([(26, (.cols .cell .cell))],
      [(6317125, 1412163350, 31), (7958622, 1413474933, 6)])]

def p163_3h : List Nat := []

theorem p163_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 502, byPair 0 30 0⟩ 5 100 21 16 16 [(0, 16), (0, 15)] p163_3h p163_3 3 4 = true := by decide +kernel
theorem p163_3_runs : codes false 100 0 p163_3 = true := by decide +kernel
theorem p163_3_hard : hardAll 12 false 100 0 p163_3h = true := by decide +kernel

/-- The exponent field 164, part 0. -/
def p164_0 : Marks := [
    ([(12, (.cols .cell .cell))],
      [(330673, 1414349810, 26), (363991, 1414403301, 26), (482571, 1414593737, 24), (537046, 1414681256, 23), (565330, 1414726705, 23),
      (858768, 1415198552, 18), (1022387, 1415461903, 16), (1309255, 1415924057, 12), (1334173, 1415964227, 11), (1338752, 1415971608, 11),
      (1356339, 1415999963, 11), (1440851, 1416136241, 10), (1505546, 1416240596, 9)])]

def p164_0h : List Nat := []

theorem p164_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 503, byPair 0 30 0⟩ 5 101 21 16 16 [(0, 16), (0, 15)] p164_0h p164_0 0 1 = true := by decide +kernel
theorem p164_0_runs : codes false 101 0 p164_0 = true := by decide +kernel
theorem p164_0_hard : hardAll 12 false 101 0 p164_0h = true := by decide +kernel

/-- The exponent field 164, part 1. -/
def p164_1 : Marks := [
    ([],
      [(2110622, 1417217849, 31), (2801210, 1418005312, 21), (2815815, 1418017149, 21), (3429677, 1418515198, 11)])]

def p164_1h : List Nat := []

theorem p164_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 503, byPair 0 30 0⟩ 5 101 21 16 16 [(0, 16), (0, 15)] p164_1h p164_1 1 2 = true := by decide +kernel
theorem p164_1_runs : codes false 101 0 p164_1 = true := by decide +kernel
theorem p164_1_hard : hardAll 12 false 101 0 p164_1h = true := by decide +kernel

/-- The exponent field 164, part 2. -/
def p164_2 : Marks := [
    ([],
      [(4482596, 1419371763, 27), (4577092, 1419448772, 26), (4688332, 1419539454, 24), (5431400, 1420145945, 13), (5729309, 1420389452, 8),
      (5911993, 1420538872, 5)])]

def p164_2h : List Nat := []

theorem p164_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 503, byPair 0 30 0⟩ 5 101 21 16 16 [(0, 16), (0, 15)] p164_2h p164_2 2 3 = true := by decide +kernel
theorem p164_2_runs : codes false 101 0 p164_2 = true := by decide +kernel
theorem p164_2_hard : hardAll 12 false 101 0 p164_2h = true := by decide +kernel

/-- The exponent field 164, part 3. -/
def p164_3 : Marks := [
    ([],
      [(6487774, 1421010289, 29), (6632549, 1421128933, 26), (6848178, 1421305723, 23), (7100332, 1421512580, 19), (7425169, 1421779252, 14),
      (7747342, 1422043942, 9), (8248549, 1422456123, 2), (8327487, 1422521082, 0), (8336832, 1422528773, 0)])]

def p164_3h : List Nat := []

theorem p164_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 503, byPair 0 30 0⟩ 5 101 21 16 16 [(0, 16), (0, 15)] p164_3h p164_3 3 4 = true := by decide +kernel
theorem p164_3_runs : codes false 101 0 p164_3 = true := by decide +kernel
theorem p164_3_hard : hardAll 12 false 101 0 p164_3h = true := by decide +kernel

/-- The exponent field 165, part 0. -/
def p165_0 : Marks := [
    ([],
      [(386021, 1423207412, 26), (518114, 1423425300, 24), (761387, 1423826899, 20), (869109, 1424004859, 18), (956916, 1424149976, 17),
      (1043876, 1424293744, 16), (1197154, 1424547274, 13), (1714060, 1425403383, 5), (1914441, 1425735708, 2)])]

def p165_0h : List Nat := []

theorem p165_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 504, byPair 0 30 0⟩ 5 102 21 16 16 [(0, 16), (0, 15)] p165_0h p165_0 0 1 = true := by decide +kernel
theorem p165_0_runs : codes false 102 0 p165_0 = true := by decide +kernel
theorem p165_0_hard : hardAll 12 false 102 0 p165_0h = true := by decide +kernel

/-- The exponent field 165, part 1. -/
def p165_1 : Marks := [
    ([(31, (.cols .cell .cell))],
      [(2375110, 1426281993, 27), (2760618, 1426602525, 21), (2987889, 1426791687, 18), (3134857, 1426914087, 16), (3663241, 1427354623, 8),
      (3748092, 1427425435, 6), (3862306, 1427520781, 5)])]

def p165_1h : List Nat := []

theorem p165_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 504, byPair 0 30 0⟩ 5 102 21 16 16 [(0, 16), (0, 15)] p165_1h p165_1 1 2 = true := by decide +kernel
theorem p165_1_runs : codes false 102 0 p165_1 = true := by decide +kernel
theorem p165_1_hard : hardAll 12 false 102 0 p165_1h = true := by decide +kernel

/-- The exponent field 165, part 2. -/
def p165_2 : Marks := [
    ([],
      [(6083210, 1429381060, 3), (6120862, 1429412696, 2), (6269861, 1429537914, 0)])]

def p165_2h : List Nat := []

theorem p165_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 504, byPair 0 30 0⟩ 5 102 21 16 16 [(0, 16), (0, 15)] p165_2h p165_2 2 3 = true := by decide +kernel
theorem p165_2_runs : codes false 102 0 p165_2 = true := by decide +kernel
theorem p165_2_hard : hardAll 12 false 102 0 p165_2h = true := by decide +kernel

/-- The exponent field 165, part 3. -/
def p165_3 : Marks := [
    ([],
      [(6578183, 1429797175, 27), (6696225, 1429896487, 25), (7444556, 1430526741, 14), (7619905, 1430674584, 11), (8017435, 1431009977, 5),
      (8122976, 1431099073, 4)])]

def p165_3h : List Nat := []

theorem p165_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 504, byPair 0 30 0⟩ 5 102 21 16 16 [(0, 16), (0, 15)] p165_3h p165_3 3 4 = true := by decide +kernel
theorem p165_3_runs : codes false 102 0 p165_3 = true := by decide +kernel
theorem p165_3_hard : hardAll 12 false 102 0 p165_3h = true := by decide +kernel

end AsIf.Lgamma
