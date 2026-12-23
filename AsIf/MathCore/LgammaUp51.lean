import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf`: positive inputs. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 190, part 0. -/
def p190_0 : Marks := [
    ([],
      [(62248, 1638660136, 31), (132304, 1638755762, 29), (918356, 1639829920, 17), (1101245, 1640080146, 15), (1111310, 1640093920, 15),
      (1155052, 1640153784, 14), (1182255, 1640191018, 13), (1249017, 1640282406, 12), (1295713, 1640346334, 12), (1352856, 1640424576, 11),
      (1382922, 1640465747, 10), (1453033, 1640561765, 9), (1494427, 1640618462, 9), (1560714, 1640709265, 8)])]

def p190_0h : List Nat := []

theorem p190_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 530, byPair 0 30 0⟩ 5 127 21 16 16 [(0, 16)] p190_0h p190_0 0 1 = true := by decide +kernel
theorem p190_0_runs : codes false 127 0 p190_0 = true := by decide +kernel
theorem p190_0_hard : hardAll 12 false 127 0 p190_0h = true := by decide +kernel

/-- The exponent field 190, part 1. -/
def p190_1 : Marks := [
    ([],
      [(2107007, 1641458129, 31), (2228317, 1641624543, 29), (2787118, 1642391668, 21), (3426367, 1643270300, 11), (3521173, 1643400702, 10),
      (4064363, 1644148287, 1), (4174118, 1644233300, 0)])]

def p190_1h : List Nat := []

theorem p190_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 530, byPair 0 30 0⟩ 5 127 21 16 16 [(0, 16)] p190_1h p190_1 1 2 = true := by decide +kernel
theorem p190_1_runs : codes false 127 0 p190_1 = true := by decide +kernel
theorem p190_1_hard : hardAll 12 false 127 0 p190_1h = true := by decide +kernel

/-- The exponent field 190, part 2. -/
def p190_2 : Marks := [
    ([],
      [(4531994, 1644479822, 26), (5240350, 1644968224, 16), (5428335, 1645097936, 13), (5527244, 1645166200, 11), (5726525, 1645303770, 8),
      (6033807, 1645515985, 3)])]

def p190_2h : List Nat := []

theorem p190_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 530, byPair 0 30 0⟩ 5 127 21 16 16 [(0, 16)] p190_2h p190_2 2 3 = true := by decide +kernel
theorem p190_2_runs : codes false 127 0 p190_2 = true := by decide +kernel
theorem p190_2_hard : hardAll 12 false 127 0 p190_2h = true := by decide +kernel

/-- The exponent field 190, part 3. -/
def p190_3 : Marks := [
    ([],
      [(7793451, 1646733132, 9), (7905221, 1646810547, 7), (8254211, 1647052348, 2), (8284120, 1647073075, 1)])]

def p190_3h : List Nat := []

theorem p190_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 530, byPair 0 30 0⟩ 5 127 21 16 16 [(0, 16)] p190_3h p190_3 3 4 = true := by decide +kernel
theorem p190_3_runs : codes false 127 0 p190_3 = true := by decide +kernel
theorem p190_3_hard : hardAll 12 false 127 0 p190_3h = true := by decide +kernel

/-- The exponent field 191, part 0. -/
def p191_0 : Marks := [
    ([(20, (.cols .cell .cell))],
      [(129762, 1647325416, 30), (556122, 1647917009, 23), (965518, 1648485662, 17), (1038567, 1648587187, 16), (1063445, 1648621767, 15),
      (1532815, 1649274560, 8), (1719064, 1649533787, 5), (1920224, 1649813888, 2)])]

def p191_0h : List Nat := []

theorem p191_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 531, byPair 0 30 0⟩ 5 128 21 16 16 [(0, 16), (0, 15)] p191_0h p191_0 0 1 = true := by decide +kernel
theorem p191_0_runs : codes false 128 0 p191_0 = true := by decide +kernel
theorem p191_0_hard : hardAll 12 false 128 0 p191_0h = true := by decide +kernel

/-- The exponent field 191, part 1. -/
def p191_1 : Marks := [
    ([],
      [(2527451, 1650660143, 25), (2904593, 1651186278, 19), (2926675, 1651217097, 19), (3031748, 1651363756, 17), (3062929, 1651407285, 17),
      (3177108, 1651566699, 15), (3327141, 1651776225, 13), (3418731, 1651904162, 11), (3979777, 1652622058, 3)])]

def p191_1h : List Nat := []

theorem p191_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 531, byPair 0 30 0⟩ 5 128 21 16 16 [(0, 16), (0, 15)] p191_1h p191_1 1 2 = true := by decide +kernel
theorem p191_1_runs : codes false 128 0 p191_1 = true := by decide +kernel
theorem p191_1_hard : hardAll 12 false 128 0 p191_1h = true := by decide +kernel

/-- The exponent field 191, part 2. -/
def p191_2 : Marks := [
    ([],
      [(4879277, 1653251501, 21), (6054854, 1654075560, 3)])]

def p191_2h : List Nat := []

theorem p191_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 531, byPair 0 30 0⟩ 5 128 21 16 16 [(0, 16), (0, 15)] p191_2h p191_2 2 3 = true := by decide +kernel
theorem p191_2_runs : codes false 128 0 p191_2 = true := by decide +kernel
theorem p191_2_hard : hardAll 12 false 128 0 p191_2h = true := by decide +kernel

/-- The exponent field 191, part 3. -/
def p191_3 : Marks := [
    ([],
      [(6956686, 1654708751, 21), (7279835, 1654935843, 16), (8201562, 1655584148, 2)])]

def p191_3h : List Nat := []

theorem p191_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 531, byPair 0 30 0⟩ 5 128 21 16 16 [(0, 16), (0, 15)] p191_3h p191_3 3 4 = true := by decide +kernel
theorem p191_3_runs : codes false 128 0 p191_3 = true := by decide +kernel
theorem p191_3_hard : hardAll 12 false 128 0 p191_3h = true := by decide +kernel

/-- The exponent field 192, part 0. -/
def p192_0 : Marks := [
    ([(8, (.cols .cell .cell))],
      [(183559, 1655974313, 29), (516081, 1656442914, 24), (716437, 1656725450, 21), (1156473, 1657346455, 14), (1180777, 1657380772, 13),
      (1274355, 1657512925, 12), (1380227, 1657662475, 10), (1470466, 1657789969, 9), (1623250, 1658005891, 7), (1923192, 1658429993, 2),
      (1944884, 1658460674, 2)])]

def p192_0h : List Nat := []

theorem p192_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 532, byPair 0 30 0⟩ 5 129 21 16 16 [(0, 16), (0, 15)] p192_0h p192_0 0 1 = true := by decide +kernel
theorem p192_0_runs : codes false 129 0 p192_0 = true := by decide +kernel
theorem p192_0_hard : hardAll 12 false 129 0 p192_0h = true := by decide +kernel

/-- The exponent field 192, part 1. -/
def p192_1 : Marks := [
    ([],
      [(2221011, 1658851362, 30), (2456364, 1659184538, 26), (2608044, 1659399346, 24), (2813230, 1659690035, 21), (2963117, 1659902455, 18),
      (2985973, 1659934851, 18), (3122793, 1660128816, 16), (3157747, 1660178377, 15), (3389235, 1660506685, 12)])]

def p192_1h : List Nat := []

theorem p192_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 532, byPair 0 30 0⟩ 5 129 21 16 16 [(0, 16), (0, 15)] p192_1h p192_1 1 2 = true := by decide +kernel
theorem p192_1_runs : codes false 129 0 p192_1 = true := by decide +kernel
theorem p192_1_hard : hardAll 12 false 129 0 p192_1h = true := by decide +kernel

/-- The exponent field 192, part 2. -/
def p192_2 : Marks := [
    ([],
      [])]

def p192_2h : List Nat := []

theorem p192_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 532, byPair 0 30 0⟩ 5 129 21 16 16 [(0, 16), (0, 15)] p192_2h p192_2 2 3 = true := by decide +kernel
theorem p192_2_runs : codes false 129 0 p192_2 = true := by decide +kernel
theorem p192_2_hard : hardAll 12 false 129 0 p192_2h = true := by decide +kernel

/-- The exponent field 192, part 3. -/
def p192_3 : Marks := [
    ([],
      [(6545521, 1662970311, 28), (6893215, 1663218276, 22), (7192211, 1663431609, 18), (8247249, 1664185085, 2)])]

def p192_3h : List Nat := []

theorem p192_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 532, byPair 0 30 0⟩ 5 129 21 16 16 [(0, 16), (0, 15)] p192_3h p192_3 3 4 = true := by decide +kernel
theorem p192_3_runs : codes false 129 0 p192_3 = true := by decide +kernel
theorem p192_3_hard : hardAll 12 false 129 0 p192_3h = true := by decide +kernel

end AsIf.Lgamma
