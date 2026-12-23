import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf`: positive inputs. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 175, part 0. -/
def p175_0 : Marks := [
    ([],
      [(50021, 1510072511, 31), (692909, 1510741800, 21), (778745, 1510831271, 20), (1369510, 1511447723, 11), (1407055, 1511486939, 10),
      (1745413, 1511840557, 5), (1926135, 1512029576, 2), (2083040, 1512193764, 0)])]

def p175_0h : List Nat := []

theorem p175_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 515, byPair 0 30 0⟩ 5 112 21 16 16 [(0, 16)] p175_0h p175_0 0 1 = true := by decide +kernel
theorem p175_0_runs : codes false 112 0 p175_0 = true := by decide +kernel
theorem p175_0_hard : hardAll 12 false 112 0 p175_0h = true := by decide +kernel

/-- The exponent field 175, part 1. -/
def p175_1 : Marks := [
    ([],
      [(2272989, 1512392628, 29), (2367347, 1512491454, 27), (2385804, 1512510788, 27), (3251294, 1513418483, 14), (3881615, 1514080817, 4),
      (4058849, 1514267238, 2)])]

def p175_1h : List Nat := []

theorem p175_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 515, byPair 0 30 0⟩ 5 112 21 16 16 [(0, 16)] p175_1h p175_1 1 2 = true := by decide +kernel
theorem p175_1_runs : codes false 112 0 p175_1 = true := by decide +kernel
theorem p175_1_hard : hardAll 12 false 112 0 p175_1h = true := by decide +kernel

/-- The exponent field 175, part 2. -/
def p175_2 : Marks := [
    ([],
      [(4995050, 1515253244, 19), (5391886, 1515671818, 13), (5800281, 1516102958, 7), (6222167, 1516548724, 1)])]

def p175_2h : List Nat := []

theorem p175_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 515, byPair 0 30 0⟩ 5 112 21 16 16 [(0, 16)] p175_2h p175_2 2 3 = true := by decide +kernel
theorem p175_2_runs : codes false 112 0 p175_2 = true := by decide +kernel
theorem p175_2_hard : hardAll 12 false 112 0 p175_2h = true := by decide +kernel

/-- The exponent field 175, part 3. -/
def p175_3 : Marks := [
    ([],
      [(6526294, 1516870303, 28), (6615674, 1516964849, 27), (6663826, 1517015792, 26), (6678152, 1517030948, 26), (6943322, 1517311576, 22),
      (6955084, 1517324027, 21), (7007417, 1517379429, 21), (7117792, 1517496295, 19), (7258172, 1517644966, 17), (7314266, 1517704384, 16),
      (7709036, 1518122724, 10)])]

def p175_3h : List Nat := [7640362]

theorem p175_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 515, byPair 0 30 0⟩ 5 112 21 16 16 [(0, 16)] p175_3h p175_3 3 4 = true := by decide +kernel
theorem p175_3_runs : codes false 112 0 p175_3 = true := by decide +kernel
theorem p175_3_hard : hardAll 12 false 112 0 p175_3h = true := by decide +kernel

/-- The exponent field 176, part 0. -/
def p176_0 : Marks := [
    ([],
      [(106370, 1518703731, 30), (124830, 1518723332, 30), (200578, 1518803775, 28), (420058, 1519036975, 25), (551779, 1519177014, 23),
      (864363, 1519509576, 18), (906228, 1519554141, 18), (962874, 1519614451, 17), (1546960, 1520236931, 8), (1756519, 1520460530, 5),
      (1831758, 1520540844, 4), (1839691, 1520549312, 3), (1954800, 1520672221, 2), (1957435, 1520675034, 2), (1974327, 1520693075, 1),
      (2057719, 1520782147, 0)])]

def p176_0h : List Nat := []

theorem p176_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 516, byPair 0 30 0⟩ 5 113 21 16 16 [(0, 16), (0, 15)] p176_0h p176_0 0 1 = true := by decide +kernel
theorem p176_0_runs : codes false 113 0 p176_0 = true := by decide +kernel
theorem p176_0_hard : hardAll 12 false 113 0 p176_0h = true := by decide +kernel

/-- The exponent field 176, part 1. -/
def p176_1 : Marks := [
    ([],
      [(2143085, 1520873348, 31), (3160279, 1521961699, 15), (3233972, 1522040659, 14), (3409250, 1522228523, 11), (3427262, 1522247834, 11),
      (3753391, 1522597611, 6), (4103481, 1522973392, 1), (4107910, 1522978148, 1)])]

def p176_1h : List Nat := []

theorem p176_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 516, byPair 0 30 0⟩ 5 113 21 16 16 [(0, 16), (0, 15)] p176_1h p176_1 1 2 = true := by decide +kernel
theorem p176_1_runs : codes false 113 0 p176_1 = true := by decide +kernel
theorem p176_1_hard : hardAll 12 false 113 0 p176_1h = true := by decide +kernel

/-- The exponent field 176, part 2. -/
def p176_2 : Marks := [
    ([],
      [(5170239, 1524120289, 17), (6238375, 1525271299, 0), (6262416, 1525297234, 0)])]

def p176_2h : List Nat := []

theorem p176_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 516, byPair 0 30 0⟩ 5 113 21 16 16 [(0, 16), (0, 15)] p176_2h p176_2 2 3 = true := by decide +kernel
theorem p176_2_runs : codes false 113 0 p176_2 = true := by decide +kernel
theorem p176_2_hard : hardAll 12 false 113 0 p176_2h = true := by decide +kernel

/-- The exponent field 176, part 3. -/
def p176_3 : Marks := [
    ([(12, (.cols .cell .cell))],
      [(6664824, 1525731525, 26), (6692333, 1525761227, 25), (6727945, 1525799679, 25), (7097015, 1526198334, 19), (7464339, 1526595377, 14),
      (7802191, 1526843728, 8), (8351112, 1527140818, 0)])]

def p176_3h : List Nat := []

theorem p176_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 516, byPair 0 30 0⟩ 5 113 21 16 16 [(0, 16), (0, 15)] p176_3h p176_3 3 4 = true := by decide +kernel
theorem p176_3_runs : codes false 113 0 p176_3 = true := by decide +kernel
theorem p176_3_hard : hardAll 12 false 113 0 p176_3h = true := by decide +kernel

/-- The exponent field 177, part 0. -/
def p177_0 : Marks := [
    ([(23, (.cols .cell (.cols .cell .cell)))],
      [(296914, 1527482856, 27), (869110, 1528103767, 18), (999036, 1528244910, 16), (1118347, 1528374573, 14), (1176877, 1528438197, 14),
      (1276342, 1528546346, 12), (1816198, 1529133886, 4), (2075586, 1529416504, 0)])]

def p177_0h : List Nat := []

theorem p177_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 517, byPair 0 30 0⟩ 5 114 21 16 16 [(0, 16), (0, 15), (0, 14)] p177_0h p177_0 0 1 = true := by decide +kernel
theorem p177_0_runs : codes false 114 0 p177_0 = true := by decide +kernel
theorem p177_0_hard : hardAll 12 false 114 0 p177_0h = true := by decide +kernel

/-- The exponent field 177, part 1. -/
def p177_1 : Marks := [
    ([],
      [(2888664, 1530303682, 19), (3336757, 1530793404, 13), (3379519, 1530840167, 12), (3911206, 1531422002, 4), (4102630, 1531631658, 1),
      (4185475, 1531722422, 0)])]

def p177_1h : List Nat := []

theorem p177_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 517, byPair 0 30 0⟩ 5 114 21 16 16 [(0, 16), (0, 15), (0, 14)] p177_1h p177_1 1 2 = true := by decide +kernel
theorem p177_1_runs : codes false 114 0 p177_1 = true := by decide +kernel
theorem p177_1_hard : hardAll 12 false 114 0 p177_1h = true := by decide +kernel

/-- The exponent field 177, part 2. -/
def p177_2 : Marks := [
    ([],
      [(5070117, 1532692667, 18), (6071394, 1533793021, 3)])]

def p177_2h : List Nat := []

theorem p177_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 517, byPair 0 30 0⟩ 5 114 21 16 16 [(0, 16), (0, 15), (0, 14)] p177_2h p177_2 2 3 = true := by decide +kernel
theorem p177_2_runs : codes false 114 0 p177_2 = true := by decide +kernel
theorem p177_2_hard : hardAll 12 false 114 0 p177_2h = true := by decide +kernel

/-- The exponent field 177, part 3. -/
def p177_3 : Marks := [
    ([(17, (.cols .cell .cell))],
      [(6476193, 1534238498, 29), (6628487, 1534406186, 26), (6730652, 1534518706, 25), (7399034, 1535185307, 15), (7708806, 1535356163, 10),
      (7996851, 1535515120, 5), (8083014, 1535562684, 4)])]

def p177_3h : List Nat := []

theorem p177_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 517, byPair 0 30 0⟩ 5 114 21 16 16 [(0, 16), (0, 15), (0, 14)] p177_3h p177_3 3 4 = true := by decide +kernel
theorem p177_3_runs : codes false 114 0 p177_3 = true := by decide +kernel
theorem p177_3_hard : hardAll 12 false 114 0 p177_3h = true := by decide +kernel

end AsIf.Lgamma
