import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf`: positive inputs. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 193, part 0. -/
def p193_0 : Marks := [
    ([(8, (.cols .cell .cell))],
      [(148028, 1664497784, 29), (417926, 1664883915, 25), (711351, 1665303997, 21), (715523, 1665309971, 21), (1408655, 1666303462, 10),
      (1582882, 1666553432, 7), (1629686, 1666620600, 7), (1630141, 1666621253, 7), (1719591, 1666749642, 5), (1760440, 1666808281, 5),
      (2009345, 1667165696, 1)])]

def p193_0h : List Nat := []

theorem p193_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 533, byPair 0 30 0⟩ 5 130 21 16 16 [(0, 16), (0, 15)] p193_0h p193_0 0 1 = true := by decide +kernel
theorem p193_0_runs : codes false 130 0 p193_0 = true := by decide +kernel
theorem p193_0_hard : hardAll 12 false 130 0 p193_0h = true := by decide +kernel

/-- The exponent field 193, part 1. -/
def p193_1 : Marks := [
    ([],
      [(2975331, 1668554527, 18), (2989548, 1668574988, 18), (3134156, 1668783128, 16), (3205984, 1668886533, 15), (3417575, 1669191228, 11)])]

def p193_1h : List Nat := []

theorem p193_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 533, byPair 0 30 0⟩ 5 130 21 16 16 [(0, 16), (0, 15)] p193_1h p193_1 1 2 = true := by decide +kernel
theorem p193_1_runs : codes false 130 0 p193_1 = true := by decide +kernel
theorem p193_1_hard : hardAll 12 false 130 0 p193_1h = true := by decide +kernel

/-- The exponent field 193, part 2. -/
def p193_2 : Marks := [
    ([],
      [(5078159, 1670459721, 18), (5114631, 1670486062, 17), (5189079, 1670539835, 16), (5689347, 1670901337, 9), (5793897, 1670976922, 7),
      (5803663, 1670983982, 7), (6110912, 1671206183, 2), (6122870, 1671214832, 2), (6290409, 1671336041, 0)])]

def p193_2h : List Nat := []

theorem p193_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 533, byPair 0 30 0⟩ 5 130 21 16 16 [(0, 16), (0, 15)] p193_2h p193_2 2 3 = true := by decide +kernel
theorem p193_2_runs : codes false 130 0 p193_2 = true := by decide +kernel
theorem p193_2_hard : hardAll 12 false 130 0 p193_2h = true := by decide +kernel

/-- The exponent field 193, part 3. -/
def p193_3 : Marks := [
    ([(18, (.cols .cell .cell))],
      [(7215564, 1672005883, 17), (7252079, 1672032340, 17), (7260850, 1672038695, 17), (7802809, 1672431517, 8), (7962753, 1672547502, 6)])]

def p193_3h : List Nat := []

theorem p193_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 533, byPair 0 30 0⟩ 5 130 21 16 16 [(0, 16), (0, 15)] p193_3h p193_3 3 4 = true := by decide +kernel
theorem p193_3_runs : codes false 130 0 p193_3 = true := by decide +kernel
theorem p193_3_hard : hardAll 12 false 130 0 p193_3h = true := by decide +kernel

/-- The exponent field 194, part 0. -/
def p194_0 : Marks := [
    ([],
      [(132776, 1673049161, 29), (138624, 1673057650, 29), (200425, 1673147380, 28), (242160, 1673207983, 28), (798562, 1674016520, 19),
      (995228, 1674302560, 16), (1085644, 1674434109, 15), (1251869, 1674676025, 12), (1305844, 1674754598, 12), (1480185, 1675008451, 9),
      (1945368, 1675686260, 2), (1987547, 1675747752, 1), (2093860, 1675902765, 0)])]

def p194_0h : List Nat := []

theorem p194_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 534, byPair 0 30 0⟩ 5 131 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p194_0h p194_0 0 1 = true := by decide +kernel
theorem p194_0_runs : codes false 131 0 p194_0 = true := by decide +kernel
theorem p194_0_hard : hardAll 12 false 131 0 p194_0h = true := by decide +kernel

/-- The exponent field 194, part 1. -/
def p194_1 : Marks := [
    ([(13, (.cols (.cols (.cols .cell .cell) .cell) .cell))],
      [(2306881, 1676213467, 28), (2576850, 1676607423, 24), (2935248, 1677130738, 19), (3091410, 1677358870, 16), (3095496, 1677364841, 16),
      (3285779, 1677642911, 13), (3531963, 1677862207, 10), (3646347, 1677945845, 8), (3687494, 1677975936, 7), (3729081, 1678006351, 7)])]

def p194_1h : List Nat := []

theorem p194_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 534, byPair 0 30 0⟩ 5 131 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p194_1h p194_1 1 2 = true := by decide +kernel
theorem p194_1_runs : codes false 131 0 p194_1 = true := by decide +kernel
theorem p194_1_hard : hardAll 12 false 131 0 p194_1h = true := by decide +kernel

/-- The exponent field 194, part 2. -/
def p194_2 : Marks := [
    ([],
      [(5499591, 1679303206, 12), (5949226, 1679633133, 5), (6110024, 1679751175, 2)])]

def p194_2h : List Nat := []

theorem p194_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 534, byPair 0 30 0⟩ 5 131 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p194_2h p194_2 2 3 = true := by decide +kernel
theorem p194_2_runs : codes false 131 0 p194_2 = true := by decide +kernel
theorem p194_2_hard : hardAll 12 false 131 0 p194_2h = true := by decide +kernel

/-- The exponent field 194, part 3. -/
def p194_3 : Marks := [
    ([],
      [(6574552, 1680092340, 27), (7019746, 1680419519, 20)])]

def p194_3h : List Nat := []

theorem p194_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 534, byPair 0 30 0⟩ 5 131 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p194_3h p194_3 3 4 = true := by decide +kernel
theorem p194_3_runs : codes false 131 0 p194_3 = true := by decide +kernel
theorem p194_3_hard : hardAll 12 false 131 0 p194_3h = true := by decide +kernel

/-- The exponent field 195, part 0. -/
def p195_0 : Marks := [
    ([(16, (.cols .cell .cell)), (18, (.cols .cell .cell))],
      [(78781, 1681542797, 30), (177602, 1681688400, 29), (696528, 1682453567, 21), (713602, 1682478760, 21), (737775, 1682514427, 20),
      (755933, 1682541221, 20), (929186, 1682796930, 17), (959677, 1682841944, 17), (979301, 1682870916, 17), (1207346, 1683207685, 13),
      (1270534, 1683301029, 12), (1274839, 1683307389, 12), (1370181, 1683448257, 11), (1498766, 1683638289, 9), (1955217, 1684313282, 2),
      (1964070, 1684326381, 2)])]

def p195_0h : List Nat := [1063873]

theorem p195_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 535, byPair 0 30 0⟩ 5 132 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12), (0, 11)] p195_0h p195_0 0 1 = true := by decide +kernel
theorem p195_0_runs : codes false 132 0 p195_0 = true := by decide +kernel
theorem p195_0_hard : hardAll 12 false 132 0 p195_0h = true := by decide +kernel

/-- The exponent field 195, part 1. -/
def p195_1 : Marks := [
    ([(16, (.cols (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)) (.cols (.cols .cell .cell) .cell)))],
      [(2194776, 1684667792, 30), (2777681, 1685531101, 21), (3917038, 1686665726, 4), (4026509, 1686747011, 2)])]

def p195_1h : List Nat := []

theorem p195_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 535, byPair 0 30 0⟩ 5 132 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12), (0, 11)] p195_1h p195_1 1 2 = true := by decide +kernel
theorem p195_1_runs : codes false 132 0 p195_1 = true := by decide +kernel
theorem p195_1_hard : hardAll 12 false 132 0 p195_1h = true := by decide +kernel

/-- The exponent field 195, part 2. -/
def p195_2 : Marks := [
    ([],
      [(4269211, 1686927277, 30), (4306818, 1686955216, 30), (4592373, 1687167417, 25), (4890961, 1687389409, 21), (5756509, 1688033501, 8),
      (5806372, 1688070633, 7)])]

def p195_2h : List Nat := []

theorem p195_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 535, byPair 0 30 0⟩ 5 132 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12), (0, 11)] p195_2h p195_2 2 3 = true := by decide +kernel
theorem p195_2_runs : codes false 132 0 p195_2 = true := by decide +kernel
theorem p195_2_hard : hardAll 12 false 132 0 p195_2h = true := by decide +kernel

/-- The exponent field 195, part 3. -/
def p195_3 : Marks := [
    ([],
      [(6323839, 1688456129, 31), (6759091, 1688780599, 24), (7030682, 1688983164, 20), (7416778, 1689271258, 14), (7454335, 1689299290, 14),
      (7484984, 1689322168, 13), (7649617, 1689445069, 11), (8245375, 1689890030, 2)])]

def p195_3h : List Nat := []

theorem p195_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 535, byPair 0 30 0⟩ 5 132 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12), (0, 11)] p195_3h p195_3 3 4 = true := by decide +kernel
theorem p195_3_runs : codes false 132 0 p195_3 = true := by decide +kernel
theorem p195_3_hard : hardAll 12 false 132 0 p195_3h = true := by decide +kernel

end AsIf.Lgamma
