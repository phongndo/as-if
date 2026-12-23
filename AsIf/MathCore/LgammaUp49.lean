import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf`: positive inputs. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 184, part 0. -/
def p184_0 : Marks := [
    ([],
      [(202721, 1587403679, 28), (934925, 1588309203, 17), (1057935, 1588461511, 15), (1444695, 1588940711, 9), (1727747, 1589291718, 5),
      (1742181, 1589309623, 5), (2054185, 1589696833, 0), (2079306, 1589728023, 0)])]

def p184_0h : List Nat := []

theorem p184_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 524, byPair 0 30 0⟩ 5 121 21 16 16 [(0, 16), (0, 15), (0, 14)] p184_0h p184_0 0 1 = true := by decide +kernel
theorem p184_0_runs : codes false 121 0 p184_0 = true := by decide +kernel
theorem p184_0_hard : hardAll 12 false 121 0 p184_0h = true := by decide +kernel

/-- The exponent field 184, part 1. -/
def p184_1 : Marks := [
    ([],
      [(2140511, 1589804020, 31), (2259116, 1589951320, 29), (2265183, 1589958856, 29), (2437179, 1590172543, 26), (2494714, 1590244043, 25),
      (2794700, 1590616994, 21), (3249426, 1591182801, 14), (3346194, 1591303280, 12), (3384288, 1591350716, 12), (3494477, 1591487946, 10)])]

def p184_1h : List Nat := []

theorem p184_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 524, byPair 0 30 0⟩ 5 121 21 16 16 [(0, 16), (0, 15), (0, 14)] p184_1h p184_1 1 2 = true := by decide +kernel
theorem p184_1_runs : codes false 121 0 p184_1 = true := by decide +kernel
theorem p184_1_hard : hardAll 12 false 121 0 p184_1h = true := by decide +kernel

/-- The exponent field 184, part 2. -/
def p184_2 : Marks := [
    ([(14, (.cols .cell (.cols .cell .cell)))],
      [(4197838, 1592364656, 31), (4552014, 1592806590, 26), (4751125, 1593055171, 23), (4908547, 1593251772, 21), (5305603, 1593747904, 15)])]

def p184_2h : List Nat := []

theorem p184_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 524, byPair 0 30 0⟩ 5 121 21 16 16 [(0, 16), (0, 15), (0, 14)] p184_2h p184_2 2 3 = true := by decide +kernel
theorem p184_2_runs : codes false 121 0 p184_2 = true := by decide +kernel
theorem p184_2_hard : hardAll 12 false 121 0 p184_2h = true := by decide +kernel

/-- The exponent field 184, part 3. -/
def p184_3 : Marks := [
    ([],
      [(7540869, 1595191442, 12), (7937134, 1595440118, 6), (8073570, 1595525773, 4), (8177211, 1595590851, 3)])]

def p184_3h : List Nat := []

theorem p184_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 524, byPair 0 30 0⟩ 5 121 21 16 16 [(0, 16), (0, 15), (0, 14)] p184_3h p184_3 3 4 = true := by decide +kernel
theorem p184_3_runs : codes false 121 0 p184_3 = true := by decide +kernel
theorem p184_3_hard : hardAll 12 false 121 0 p184_3h = true := by decide +kernel

/-- The exponent field 185, part 0. -/
def p185_0 : Marks := [
    ([],
      [(921537, 1596882903, 17), (921876, 1596883330, 17), (1049693, 1597044354, 15), (1180351, 1597209013, 13), (1275532, 1597328997, 12),
      (1464939, 1597567851, 9), (1497038, 1597608341, 9), (1958699, 1598191040, 2), (2069528, 1598331023, 0)])]

def p185_0h : List Nat := []

theorem p185_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 525, byPair 0 30 0⟩ 5 122 21 16 16 [(0, 16)] p185_0h p185_0 0 1 = true := by decide +kernel
theorem p185_0_runs : codes false 122 0 p185_0 = true := by decide +kernel
theorem p185_0_hard : hardAll 12 false 122 0 p185_0h = true := by decide +kernel

/-- The exponent field 185, part 1. -/
def p185_1 : Marks := [
    ([],
      [(2304969, 1598628519, 28), (2571947, 1598966059, 24), (2630681, 1599040345, 23), (2669468, 1599089407, 23), (3010509, 1599520973, 18),
      (3747414, 1600454560, 6), (3943307, 1600702975, 3), (3958207, 1600721874, 3), (4123744, 1600931877, 1)])]

def p185_1h : List Nat := []

theorem p185_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 525, byPair 0 30 0⟩ 5 122 21 16 16 [(0, 16)] p185_1h p185_1 1 2 = true := by decide +kernel
theorem p185_1_runs : codes false 122 0 p185_1 = true := by decide +kernel
theorem p185_1_hard : hardAll 12 false 122 0 p185_1h = true := by decide +kernel

/-- The exponent field 185, part 2. -/
def p185_2 : Marks := [
    ([],
      [(4658287, 1601610471, 24), (4873851, 1601884321, 21), (4964824, 1601999925, 20), (5545317, 1602481082, 11), (5714748, 1602588872, 8),
      (6154862, 1602869015, 2)])]

def p185_2h : List Nat := []

theorem p185_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 525, byPair 0 30 0⟩ 5 122 21 16 16 [(0, 16)] p185_2h p185_2 2 3 = true := by decide +kernel
theorem p185_2_runs : codes false 122 0 p185_2 = true := by decide +kernel
theorem p185_2_hard : hardAll 12 false 122 0 p185_2h = true := by decide +kernel

/-- The exponent field 185, part 3. -/
def p185_3 : Marks := [
    ([],
      [(6316164, 1602971740, 31), (7039896, 1603432985, 20), (7052148, 1603440797, 20), (7621195, 1603803839, 11), (7782314, 1603906689, 9)])]

def p185_3h : List Nat := []

theorem p185_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 525, byPair 0 30 0⟩ 5 122 21 16 16 [(0, 16)] p185_3h p185_3 3 4 = true := by decide +kernel
theorem p185_3_runs : codes false 122 0 p185_3 = true := by decide +kernel
theorem p185_3_hard : hardAll 12 false 122 0 p185_3h = true := by decide +kernel

/-- The exponent field 186, part 0. -/
def p186_0 : Marks := [
    ([],
      [(27296, 1604328819, 31), (46672, 1604353585, 31), (437669, 1604853622, 25), (656929, 1605134267, 21), (860132, 1605394507, 18),
      (994549, 1605566732, 16), (1172365, 1605794653, 14), (1383023, 1606064806, 10), (1511852, 1606230088, 8), (1935535, 1606774025, 2),
      (2046761, 1606916911, 0), (2059221, 1606932919, 0)])]

def p186_0h : List Nat := []

theorem p186_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 526, byPair 0 30 0⟩ 5 123 21 16 16 [(0, 16), (0, 15), (0, 14)] p186_0h p186_0 0 1 = true := by decide +kernel
theorem p186_0_runs : codes false 123 0 p186_0 = true := by decide +kernel
theorem p186_0_hard : hardAll 12 false 123 0 p186_0h = true := by decide +kernel

/-- The exponent field 186, part 1. -/
def p186_1 : Marks := [
    ([(29, (.cols .cell (.cols .cell .cell)))],
      [(2141029, 1607038041, 31), (2330024, 1607280969, 28), (2351975, 1607309191, 28), (2352381, 1607309714, 28), (2782615, 1607863138, 21),
      (2831338, 1607925844, 20), (3175199, 1608368584, 15), (3922153, 1609331415, 4), (4016294, 1609452866, 2)])]

def p186_1h : List Nat := []

theorem p186_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 526, byPair 0 30 0⟩ 5 123 21 16 16 [(0, 16), (0, 15), (0, 14)] p186_1h p186_1 1 2 = true := by decide +kernel
theorem p186_1_runs : codes false 123 0 p186_1 = true := by decide +kernel
theorem p186_1_hard : hardAll 12 false 123 0 p186_1h = true := by decide +kernel

/-- The exponent field 186, part 2. -/
def p186_2 : Marks := [
    ([(30, (.cols .cell .cell))],
      [(4302583, 1609822342, 30), (5401699, 1610927703, 13), (5603832, 1611058458, 10), (5966285, 1611293033, 4), (6248920, 1611476051, 0)])]

def p186_2h : List Nat := []

theorem p186_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 526, byPair 0 30 0⟩ 5 123 21 16 16 [(0, 16), (0, 15), (0, 14)] p186_2h p186_2 2 3 = true := by decide +kernel
theorem p186_2_runs : codes false 123 0 p186_2 = true := by decide +kernel
theorem p186_2_hard : hardAll 12 false 123 0 p186_2h = true := by decide +kernel

/-- The exponent field 186, part 3. -/
def p186_3 : Marks := [
    ([],
      [(6612686, 1611711731, 27), (6633319, 1611725102, 26), (7194527, 1612088982, 18), (7641634, 1612379108, 11), (7903004, 1612548800, 7),
      (8162098, 1612717078, 3)])]

def p186_3h : List Nat := []

theorem p186_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 526, byPair 0 30 0⟩ 5 123 21 16 16 [(0, 16), (0, 15), (0, 14)] p186_3h p186_3 3 4 = true := by decide +kernel
theorem p186_3_runs : codes false 123 0 p186_3 = true := by decide +kernel
theorem p186_3_hard : hardAll 12 false 123 0 p186_3h = true := by decide +kernel

end AsIf.Lgamma
