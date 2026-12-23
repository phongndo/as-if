import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf`: positive inputs. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 129, part 0. -/
def p129_0 : Marks := [
    ([],
      [(1633, 1072003182, 31), (310651, 1073581597, 22), (332738, 1073696339, 21), (430880, 1073975527, 18), (465480, 1074066525, 17),
      (706866, 1074709790, 10), (965980, 1075416314, 2), (990506, 1075484030, 1)])]

def p129_0h : List Nat := []

theorem p129_0_ok : partOk (fun L => posG 88 18 L 7 7) ⟨88, 361, 151, 86, 5, 23, 474, byPair 0 14 35⟩ 5 66 20 15 15 [(0, 15)] p129_0h p129_0 0 1 = true := by decide +kernel
theorem p129_0_runs : codes false 66 0 p129_0 = true := by decide +kernel
theorem p129_0_hard : hardAll 12 false 66 0 p129_0h = true := by decide +kernel

/-- The exponent field 129, part 1. -/
def p129_1 : Marks := [
    ([],
      [(1209728, 1076095632, 27), (1418769, 1076689255, 20), (1540306, 1077038970, 16), (1853190, 1077954404, 7), (1910089, 1078123180, 5)]),
    ([],
      [(2247270, 1079137497, 27), (2429152, 1079694502, 21), (2636338, 1080337213, 15), (2912853, 1081208317, 7)])]

def p129_1h : List Nat := []

theorem p129_1_ok : partOk (fun L => posG 88 18 L 7 7) ⟨88, 361, 151, 86, 5, 23, 474, byPair 0 14 41⟩ 5 66 20 15 15 [(0, 15)] p129_1h p129_1 1 3 = true := by decide +kernel
theorem p129_1_runs : codes false 66 0 p129_1 = true := by decide +kernel
theorem p129_1_hard : hardAll 12 false 66 0 p129_1h = true := by decide +kernel

/-- The exponent field 129, part 2. -/
def p129_2 : Marks := [
    ([(31, (.cols .cell (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell)))],
      [(3629772, 1082832770, 17)]),
    ([],
      [(4239063, 1083858373, 30)])]

def p129_2h : List Nat := []

theorem p129_2_ok : partOk (fun L => posG 88 18 L 7 7) ⟨88, 361, 151, 86, 5, 23, 475, byPair 0 14 47⟩ 5 66 20 15 15 [(0, 15), (0, 14), (0, 13), (0, 12), (0, 11), (0, 10)] p129_2h p129_2 3 5 = true := by decide +kernel
theorem p129_2_runs : codes false 66 0 p129_2 = true := by decide +kernel
theorem p129_2_hard : hardAll 12 false 66 0 p129_2h = true := by decide +kernel

/-- The exponent field 129, part 3. -/
def p129_3 : Marks := [
    ([],
      [(5630929, 1086318725, 20), (6178784, 1087328970, 3)]),
    ([],
      [(6696030, 1088303128, 19), (6976831, 1088839990, 11)])]

def p129_3h : List Nat := []

theorem p129_3_ok : partOk (fun L => posG 88 18 L 7 7) ⟨88, 361, 151, 86, 5, 23, 475, byPair 0 14 53⟩ 5 66 20 15 15 [(0, 15)] p129_3h p129_3 5 7 = true := by decide +kernel
theorem p129_3_runs : codes false 66 0 p129_3 = true := by decide +kernel
theorem p129_3_hard : hardAll 12 false 66 0 p129_3h = true := by decide +kernel

/-- The exponent field 129, part 4. -/
def p129_4 : Marks := [
    ([(16, (.cols .cell .cell))],
      [(7408485, 1089675952, 29), (8337839, 1091018586, 1)])]

def p129_4h : List Nat := []

theorem p129_4_ok : partOk (fun L => posG 88 18 L 7 7) ⟨88, 361, 151, 86, 5, 23, 476, byPair 0 14 59⟩ 5 66 20 15 15 [(0, 15), (0, 14)] p129_4h p129_4 7 8 = true := by decide +kernel
theorem p129_4_runs : codes false 66 0 p129_4 = true := by decide +kernel
theorem p129_4_hard : hardAll 12 false 66 0 p129_4h = true := by decide +kernel

/-- The exponent field 130, part 0. -/
def p130_0 : Marks := [
    ([],
      [(247368, 1091572162, 56), (512206, 1092118442, 48), (1622943, 1094497779, 14), (1648383, 1094553858, 13), (1697681, 1094662722, 12),
      (1782145, 1094849833, 9)])]

def p130_0h : List Nat := []

theorem p130_0_ok : partOk (fun L => posG 88 20 L 5 7) ⟨88, 420, 151, 86, 5, 23, 536, byPair 0 14 71⟩ 5 67 21 15 15 [(0, 15)] p130_0h p130_0 0 1 = true := by decide +kernel
theorem p130_0_runs : codes false 67 0 p130_0 = true := by decide +kernel
theorem p130_0_hard : hardAll 12 false 67 0 p130_0h = true := by decide +kernel

/-- The exponent field 130, part 1. -/
def p130_1 : Marks := [
    ([],
      [(2782181, 1097119648, 43), (2975147, 1097568719, 37), (3149030, 1097976322, 31), (3185366, 1098061846, 30), (3380121, 1098522267, 24),
      (3413518, 1098601560, 23), (3531124, 1098881575, 20), (3545421, 1098911673, 19), (3573885, 1098945668, 18), (3662739, 1099052016, 16),
      (3743299, 1099148732, 13), (4094423, 1099573510, 3), (4177554, 1099674838, 0)]),
    ([],
      [(4240920, 1099752269, 62), (4346570, 1099881735, 59), (4442463, 1099999642, 56), (4887565, 1100551764, 42), (5417943, 1101219782, 26),
      (5619129, 1101475972, 20), (6010931, 1101979175, 8)])]

def p130_1h : List Nat := []

theorem p130_1_ok : partOk (fun L => posG 88 20 L 5 7) ⟨88, 420, 151, 86, 5, 23, 537, byPair 0 52 0⟩ 5 67 21 15 15 [(0, 15), (0, 14)] p130_1h p130_1 1 3 = true := by decide +kernel
theorem p130_1_runs : codes false 67 0 p130_1 = true := by decide +kernel
theorem p130_1_hard : hardAll 12 false 67 0 p130_1h = true := by decide +kernel

/-- The exponent field 130, part 2. -/
def p130_2 : Marks := [
    ([(50, (.cols .cell .cell))],
      [(6480057, 1102588950, 58), (6593066, 1102736996, 54), (6593316, 1102737324, 54), (6620122, 1102772506, 53), (7166123, 1103494448, 37),
      (7811803, 1104360955, 17), (8322390, 1105055609, 2)])]

def p130_2h : List Nat := []

theorem p130_2_ok : partOk (fun L => posG 88 20 L 5 7) ⟨88, 420, 151, 86, 5, 23, 537, byPair 0 52 0⟩ 5 67 21 15 15 [(0, 15), (0, 14)] p130_2h p130_2 3 4 = true := by decide +kernel
theorem p130_2_runs : codes false 67 0 p130_2 = true := by decide +kernel
theorem p130_2_hard : hardAll 12 false 67 0 p130_2h = true := by decide +kernel

end AsIf.Lgamma
