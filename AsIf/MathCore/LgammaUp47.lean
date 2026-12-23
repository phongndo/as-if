import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf`: positive inputs. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 178, part 0. -/
def p178_0 : Marks := [
    ([],
      [(41605, 1535777400, 31), (79050, 1535818774, 30), (609565, 1536405500, 22), (611913, 1536408098, 22), (801263, 1536617753, 19),
      (1394226, 1537275077, 10)])]

def p178_0h : List Nat := []

theorem p178_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 518, byPair 0 30 0⟩ 5 115 21 16 16 [(0, 16)] p178_0h p178_0 0 1 = true := by decide +kernel
theorem p178_0_runs : codes false 115 0 p178_0 = true := by decide +kernel
theorem p178_0_hard : hardAll 12 false 115 0 p178_0h = true := by decide +kernel

/-- The exponent field 178, part 1. -/
def p178_1 : Marks := [
    ([],
      [(2248125, 1538223617, 29), (2255188, 1538231472, 29), (2556010, 1538566161, 24), (2696751, 1538722836, 22), (2816901, 1538856632, 21),
      (3462431, 1539576162, 11), (3518507, 1539638719, 10), (3668828, 1539806455, 8), (3984261, 1540158619, 3)])]

def p178_1h : List Nat := []

theorem p178_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 518, byPair 0 30 0⟩ 5 115 21 16 16 [(0, 16)] p178_1h p178_1 1 2 = true := by decide +kernel
theorem p178_1_runs : codes false 115 0 p178_1 = true := by decide +kernel
theorem p178_1_hard : hardAll 12 false 115 0 p178_1h = true := by decide +kernel

/-- The exponent field 178, part 2. -/
def p178_2 : Marks := [
    ([],
      [(4346160, 1540562969, 29), (4575773, 1540819683, 26), (4722755, 1540984079, 23), (4986129, 1541278788, 19), (5145855, 1541457596, 17),
      (6130155, 1542560762, 2), (6197864, 1542636725, 1)])]

def p178_2h : List Nat := [6042723]

theorem p178_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 518, byPair 0 30 0⟩ 5 115 21 16 16 [(0, 16)] p178_2h p178_2 2 3 = true := by decide +kernel
theorem p178_2_runs : codes false 115 0 p178_2 = true := by decide +kernel
theorem p178_2_hard : hardAll 12 false 115 0 p178_2h = true := by decide +kernel

/-- The exponent field 178, part 3. -/
def p178_3 : Marks := [
    ([],
      [(6451272, 1542921116, 29), (6576381, 1543061570, 27), (6672636, 1543169655, 26), (6727882, 1543231699, 25), (6792060, 1543303781, 24),
      (7507897, 1543806114, 13), (7666155, 1543895121, 11), (7783323, 1543961034, 9), (8069893, 1544122300, 4)])]

def p178_3h : List Nat := []

theorem p178_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 518, byPair 0 30 0⟩ 5 115 21 16 16 [(0, 16)] p178_3h p178_3 3 4 = true := by decide +kernel
theorem p178_3_runs : codes false 115 0 p178_3 = true := by decide +kernel
theorem p178_3_hard : hardAll 12 false 115 0 p178_3h = true := by decide +kernel

/-- The exponent field 179, part 0. -/
def p179_0 : Marks := [
    ([],
      [(242376, 1544574859, 28), (472607, 1544834484, 24), (553453, 1544925695, 23), (1637824, 1546151234, 7), (1764332, 1546294457, 5),
      (1801662, 1546336729, 4), (1847755, 1546388930, 3), (2085822, 1546658648, 0)])]

def p179_0h : List Nat := []

theorem p179_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 519, byPair 0 30 0⟩ 5 116 21 16 16 [(0, 16), (0, 15)] p179_0h p179_0 0 1 = true := by decide +kernel
theorem p179_0_runs : codes false 116 0 p179_0 = true := by decide +kernel
theorem p179_0_hard : hardAll 12 false 116 0 p179_0h = true := by decide +kernel

/-- The exponent field 179, part 1. -/
def p179_1 : Marks := [
    ([],
      [(2294843, 1546895596, 28), (2580791, 1547219958, 24), (2975515, 1547668088, 18), (3140231, 1547855219, 16), (3576910, 1548351672, 9),
      (3729872, 1548525692, 7), (4120309, 1548970148, 1)])]

def p179_1h : List Nat := []

theorem p179_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 519, byPair 0 30 0⟩ 5 116 21 16 16 [(0, 16), (0, 15)] p179_1h p179_1 1 2 = true := by decide +kernel
theorem p179_1_runs : codes false 116 0 p179_1 = true := by decide +kernel
theorem p179_1_hard : hardAll 12 false 116 0 p179_1h = true := by decide +kernel

/-- The exponent field 179, part 2. -/
def p179_2 : Marks := [
    ([],
      [(4411592, 1549301981, 28), (4670364, 1549596951, 24), (4750939, 1549688830, 23), (4976499, 1549946116, 20), (5065959, 1550048192, 18),
      (5174961, 1550172591, 17), (5764382, 1550845740, 8), (5982327, 1551094840, 4), (6031189, 1551150701, 3)])]

def p179_2h : List Nat := []

theorem p179_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 519, byPair 0 30 0⟩ 5 116 21 16 16 [(0, 16), (0, 15)] p179_2h p179_2 2 3 = true := by decide +kernel
theorem p179_2_runs : codes false 116 0 p179_2 = true := by decide +kernel
theorem p179_2_hard : hardAll 12 false 116 0 p179_2h = true := by decide +kernel

/-- The exponent field 179, part 3. -/
def p179_3 : Marks := [
    ([(26, (.cols .cell .cell))],
      [(6832989, 1551980279, 23), (6896843, 1552016836, 22), (6972935, 1552060406, 21), (8037917, 1552670816, 5)])]

def p179_3h : List Nat := []

theorem p179_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 519, byPair 0 30 0⟩ 5 116 21 16 16 [(0, 16), (0, 15)] p179_3h p179_3 3 4 = true := by decide +kernel
theorem p179_3_runs : codes false 116 0 p179_3 = true := by decide +kernel
theorem p179_3_hard : hardAll 12 false 116 0 p179_3h = true := by decide +kernel

/-- The exponent field 180, part 0. -/
def p180_0 : Marks := [
    ([],
      [(342021, 1553264923, 26), (373033, 1553300566, 26), (429567, 1553365551, 25), (612533, 1553575945, 22), (724034, 1553704218, 20),
      (1002830, 1554025136, 16), (1006835, 1554029749, 16), (1202509, 1554255144, 13), (1764356, 1554903014, 5), (2001941, 1555177272, 1)])]

def p180_0h : List Nat := []

theorem p180_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 520, byPair 0 30 0⟩ 5 117 21 16 16 [(0, 16)] p180_0h p180_0 0 1 = true := by decide +kernel
theorem p180_0_runs : codes false 117 0 p180_0 = true := by decide +kernel
theorem p180_0_hard : hardAll 12 false 117 0 p180_0h = true := by decide +kernel

/-- The exponent field 180, part 1. -/
def p180_1 : Marks := [
    ([],
      [(2208454, 1555415798, 30), (3010349, 1556343176, 18), (3186645, 1556547300, 15), (3194172, 1556556017, 15), (3247864, 1556618201, 14),
      (3477489, 1556884235, 10), (3612072, 1557040223, 8), (3793990, 1557251148, 6), (3877267, 1557347731, 4), (4010386, 1557502159, 2),
      (4129549, 1557640433, 0)])]

def p180_1h : List Nat := []

theorem p180_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 520, byPair 0 30 0⟩ 5 117 21 16 16 [(0, 16)] p180_1h p180_1 1 2 = true := by decide +kernel
theorem p180_1_runs : codes false 117 0 p180_1 = true := by decide +kernel
theorem p180_1_hard : hardAll 12 false 117 0 p180_1h = true := by decide +kernel

/-- The exponent field 180, part 2. -/
def p180_2 : Marks := [
    ([],
      [(4353878, 1557900837, 29), (4979251, 1558627424, 20), (5001783, 1558653619, 19), (5287436, 1558985825, 15), (5492124, 1559223986, 12),
      (5680105, 1559442792, 9), (6062391, 1559888003, 3), (6125817, 1559961901, 2)])]

def p180_2h : List Nat := []

theorem p180_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 520, byPair 0 30 0⟩ 5 117 21 16 16 [(0, 16)] p180_2h p180_2 2 3 = true := by decide +kernel
theorem p180_2_runs : codes false 117 0 p180_2 = true := by decide +kernel
theorem p180_2_hard : hardAll 12 false 117 0 p180_2h = true := by decide +kernel

/-- The exponent field 180, part 3. -/
def p180_3 : Marks := [
    ([],
      [(6376502, 1560254056, 30), (7699209, 1561039407, 10)])]

def p180_3h : List Nat := []

theorem p180_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 520, byPair 0 30 0⟩ 5 117 21 16 16 [(0, 16)] p180_3h p180_3 3 4 = true := by decide +kernel
theorem p180_3_runs : codes false 117 0 p180_3 = true := by decide +kernel
theorem p180_3_hard : hardAll 12 false 117 0 p180_3h = true := by decide +kernel

end AsIf.Lgamma
