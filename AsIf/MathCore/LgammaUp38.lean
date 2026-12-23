import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf`: positive inputs. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 151, part 0. -/
def p151_0 : Marks := [
    ([(29, (.cols .cell .cell)), (30, (.cols .cell (.cols .cell (.cols (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)) .cell))))],
      [(50129, 1299956327, 31), (131528, 1300125701, 29), (455329, 1300517328, 25), (478157, 1300541140, 24), (479824, 1300542878, 24),
      (694511, 1300767000, 21), (809337, 1300887004, 19), (1174671, 1301269399, 14), (1397173, 1301502723, 10), (1439550, 1301547196, 10),
      (1603676, 1301719551, 7), (1641924, 1301759741, 6), (2003495, 1302140116, 1), (2042294, 1302180981, 0), (2048029, 1302187022, 0)])]

def p151_0h : List Nat := []

theorem p151_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 490, byPair 0 30 0⟩ 5 88 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12), (0, 11), (0, 10), (0, 9)] p151_0h p151_0 0 1 = true := by decide +kernel
theorem p151_0_runs : codes false 88 0 p151_0 = true := by decide +kernel
theorem p151_0_hard : hardAll 12 false 88 0 p151_0h = true := by decide +kernel

/-- The exponent field 151, part 1. -/
def p151_1 : Marks := [
    ([],
      [(2373689, 1302530378, 27), (2627749, 1302798672, 23), (2667071, 1302840230, 23), (2788414, 1302968528, 21), (3135291, 1303335738, 16),
      (3597542, 1303826096, 9), (3660575, 1303893049, 8), (3661441, 1303893968, 8), (3740020, 1303977464, 6), (3965058, 1304216756, 3),
      (4170090, 1304434997, 0)])]

def p151_1h : List Nat := []

theorem p151_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 490, byPair 0 30 0⟩ 5 88 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12), (0, 11), (0, 10), (0, 9)] p151_1h p151_1 1 2 = true := by decide +kernel
theorem p151_1_runs : codes false 88 0 p151_1 = true := by decide +kernel
theorem p151_1_hard : hardAll 12 false 88 0 p151_1h = true := by decide +kernel

/-- The exponent field 151, part 2. -/
def p151_2 : Marks := [
    ([],
      [(4681024, 1304979753, 24), (4991044, 1305310907, 19), (5110490, 1305438616, 18), (5230278, 1305566758, 16), (5882224, 1306265304, 6),
      (5882937, 1306266069, 6), (6045190, 1306440213, 3), (6081748, 1306479466, 3)])]

def p151_2h : List Nat := []

theorem p151_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 490, byPair 0 30 0⟩ 5 88 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12), (0, 11), (0, 10), (0, 9)] p151_2h p151_2 2 3 = true := by decide +kernel
theorem p151_2_runs : codes false 88 0 p151_2 = true := by decide +kernel
theorem p151_2_hard : hardAll 12 false 88 0 p151_2h = true := by decide +kernel

/-- The exponent field 151, part 3. -/
def p151_3 : Marks := [
    ([(4, (.cols .cell .cell)), (5, (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell) .cell)), (26, (.cols .cell .cell))],
      [(6395817, 1306816925, 30), (6636361, 1307075664, 26), (6844226, 1307299448, 23), (7020052, 1307488877, 20), (7112977, 1307589042, 19),
      (7143772, 1307622243, 18), (7362581, 1307858264, 15), (8105642, 1308642013, 4)])]

def p151_3h : List Nat := []

theorem p151_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 490, byPair 0 30 0⟩ 5 88 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12), (0, 11), (0, 10), (0, 9)] p151_3h p151_3 3 4 = true := by decide +kernel
theorem p151_3_runs : codes false 88 0 p151_3 = true := by decide +kernel
theorem p151_3_hard : hardAll 12 false 88 0 p151_3h = true := by decide +kernel

/-- The exponent field 152, part 0. -/
def p152_0 : Marks := [
    ([],
      [(84886, 1308887132, 30), (106092, 1308910114, 30), (355033, 1309180149, 26), (521517, 1309360989, 24), (650496, 1309501223, 22),
      (1082860, 1309972145, 15), (1318664, 1310229502, 11), (1447385, 1310370141, 9), (1595844, 1310532475, 7), (1642425, 1310583437, 6),
      (1666838, 1310610153, 6), (1836490, 1310795904, 3), (1871487, 1310834243, 3), (1995698, 1310970380, 1), (2068080, 1311049753, 0)])]

def p152_0h : List Nat := []

theorem p152_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 491, byPair 0 30 0⟩ 5 89 21 16 16 [(0, 16), (0, 15)] p152_0h p152_0 0 1 = true := by decide +kernel
theorem p152_0_runs : codes false 89 0 p152_0 = true := by decide +kernel
theorem p152_0_hard : hardAll 12 false 89 0 p152_0h = true := by decide +kernel

/-- The exponent field 152, part 1. -/
def p152_1 : Marks := [
    ([],
      [(2673701, 1311715084, 23), (2828727, 1311885732, 20), (3088026, 1312171459, 16), (3507643, 1312634615, 10), (3517576, 1312645590, 10),
      (3819727, 1312979684, 5), (4161154, 1313357766, 0)])]

def p152_1h : List Nat := []

theorem p152_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 491, byPair 0 30 0⟩ 5 89 21 16 16 [(0, 16), (0, 15)] p152_1h p152_1 1 2 = true := by decide +kernel
theorem p152_1_runs : codes false 89 0 p152_1 = true := by decide +kernel
theorem p152_1_hard : hardAll 12 false 89 0 p152_1h = true := by decide +kernel

/-- The exponent field 152, part 2. -/
def p152_2 : Marks := [
    ([(8, (.cols .cell .cell))],
      [(4248192, 1313454242, 31), (4551287, 1313790494, 26), (4785229, 1314050333, 22), (4841762, 1314113162, 22), (5872125, 1315260877, 6),
      (5928662, 1315323991, 5), (6078755, 1315491612, 3)])]

def p152_2h : List Nat := []

theorem p152_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 491, byPair 0 30 0⟩ 5 89 21 16 16 [(0, 16), (0, 15)] p152_2h p152_2 2 3 = true := by decide +kernel
theorem p152_2_runs : codes false 89 0 p152_2 = true := by decide +kernel
theorem p152_2_hard : hardAll 12 false 89 0 p152_2h = true := by decide +kernel

/-- The exponent field 152, part 3. -/
def p152_3 : Marks := [
    ([],
      [(6799428, 1316297784, 24), (6973509, 1316492841, 21), (7173325, 1316716887, 18), (7206439, 1316754033, 18), (7393350, 1316963779, 15),
      (7585875, 1317095713, 12)])]

def p152_3h : List Nat := []

theorem p152_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 491, byPair 0 30 0⟩ 5 89 21 16 16 [(0, 16), (0, 15)] p152_3h p152_3 3 4 = true := by decide +kernel
theorem p152_3_runs : codes false 89 0 p152_3 = true := by decide +kernel
theorem p152_3_hard : hardAll 12 false 89 0 p152_3h = true := by decide +kernel

/-- The exponent field 153, part 0. -/
def p153_0 : Marks := [
    ([],
      [(39365, 1317591533, 31), (59092, 1317613760, 31), (375529, 1317970688, 26), (441381, 1318045057, 25), (493149, 1318103541, 24),
      (494642, 1318105229, 24), (594324, 1318217899, 22), (636369, 1318265442, 22), (776124, 1318423563, 20), (812142, 1318464337, 19),
      (905878, 1318570488, 18), (1430667, 1319165864, 10)])]

def p153_0h : List Nat := []

theorem p153_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 492, byPair 0 30 0⟩ 5 90 21 16 16 [(0, 16), (0, 15), (0, 14)] p153_0h p153_0 0 1 = true := by decide +kernel
theorem p153_0_runs : codes false 90 0 p153_0 = true := by decide +kernel
theorem p153_0_hard : hardAll 12 false 90 0 p153_0h = true := by decide +kernel

/-- The exponent field 153, part 1. -/
def p153_1 : Marks := [
    ([(17, (.cols .cell .cell))],
      [(2188372, 1320028556, 30), (2248126, 1320096736, 29), (2345060, 1320207385, 28), (2569334, 1320463600, 24), (2579635, 1320475376, 24),
      (2722840, 1320639134, 22), (3080205, 1321048291, 16), (3142636, 1321119842, 16), (3144947, 1321122492, 16), (3397901, 1321412615, 12),
      (3407153, 1321423233, 12), (3438273, 1321458952, 11), (3712728, 1321774178, 7), (4002099, 1322106957, 2), (4134238, 1322259059, 0)])]

def p153_1h : List Nat := []

theorem p153_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 492, byPair 0 30 0⟩ 5 90 21 16 16 [(0, 16), (0, 15), (0, 14)] p153_1h p153_1 1 2 = true := by decide +kernel
theorem p153_1_runs : codes false 90 0 p153_1 = true := by decide +kernel
theorem p153_1_hard : hardAll 12 false 90 0 p153_1h = true := by decide +kernel

/-- The exponent field 153, part 2. -/
def p153_2 : Marks := [
    ([(25, (.cols .cell .cell))],
      [(4698371, 1322909388, 24), (4709429, 1322922151, 24), (4806409, 1323034108, 22), (5175771, 1323460921, 17), (5188045, 1323475116, 16),
      (5324029, 1323632418, 14), (5594266, 1323945268, 10), (5852661, 1324244715, 6)])]

def p153_2h : List Nat := []

theorem p153_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 492, byPair 0 30 0⟩ 5 90 21 16 16 [(0, 16), (0, 15), (0, 14)] p153_2h p153_2 2 3 = true := by decide +kernel
theorem p153_2_runs : codes false 90 0 p153_2 = true := by decide +kernel
theorem p153_2_hard : hardAll 12 false 90 0 p153_2h = true := by decide +kernel

/-- The exponent field 153, part 3. -/
def p153_3 : Marks := [
    ([(32, (.cols (.cols .cell .cell) .cell))],
      [(6297869, 1324761340, 31), (6298687, 1324762290, 31), (6312708, 1324778574, 31), (6630454, 1325147827, 26), (6936413, 1325451922, 22),
      (7149844, 1325576188, 18), (7663239, 1325875474, 11), (7975403, 1326057705, 6)])]

def p153_3h : List Nat := []

theorem p153_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 492, byPair 0 30 0⟩ 5 90 21 16 16 [(0, 16), (0, 15), (0, 14)] p153_3h p153_3 3 4 = true := by decide +kernel
theorem p153_3_runs : codes false 90 0 p153_3 = true := by decide +kernel
theorem p153_3_hard : hardAll 12 false 90 0 p153_3h = true := by decide +kernel

end AsIf.Lgamma
