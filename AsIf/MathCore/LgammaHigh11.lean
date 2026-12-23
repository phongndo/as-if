import AsIf.MathCore.LgammaSweep
import AsIf.MathCore.LgammaEnd

/-! Sweeps of `lgammaf`: inputs from `2^70` on. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 228, part 0. -/
def p228_0 : Marks := [
    ([],
      [(313532, 1963933717, 27), (378291, 1964004597, 26), (384255, 1964011124, 26), (442538, 1964074923, 25), (595369, 1964242243, 22),
      (715571, 1964373871, 21), (730503, 1964390224, 20), (781752, 1964446353, 20), (830458, 1964499701, 19), (983971, 1964667871, 16)])]

def p228_0h : List Nat := [811073]

theorem p228_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 569, byPair 0 30 0⟩ 5 165 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12)] p228_0h p228_0 0 1 = true := by decide +kernel
theorem p228_0_runs : codes false 165 0 p228_0 = true := by decide +kernel
theorem p228_0_hard : hardAll 0 false 165 0 (p228_0h.filter fun y => Nat.blt ((165+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 228, part 1. -/
def p228_1 : Marks := [
    ([],
      [(2361813, 1966178952, 27), (2943704, 1966817965, 19), (3161164, 1967056893, 15), (3694839, 1967643521, 7), (3742035, 1967695418, 6)])]

def p228_1h : List Nat := []

theorem p228_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 569, byPair 0 30 0⟩ 5 165 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12)] p228_1h p228_1 1 2 = true := by decide +kernel
theorem p228_1_runs : codes false 165 0 p228_1 = true := by decide +kernel
theorem p228_1_hard : hardAll 0 false 165 0 (p228_1h.filter fun y => Nat.blt ((165+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 228, part 2. -/
def p228_2 : Marks := [
    ([(14, (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell))],
      [(4525742, 1968557598, 26), (4548658, 1968582820, 26), (4785094, 1968843085, 22), (4992610, 1969071571, 19), (5050701, 1969135540, 18),
      (5190952, 1969290002, 16), (5229642, 1969332615, 16), (5412196, 1969533707, 13), (5633534, 1969777573, 10), (5988365, 1970168631, 4),
      (6067000, 1970255312, 3), (6175196, 1970374591, 1)])]

def p228_2h : List Nat := []

theorem p228_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 569, byPair 0 30 0⟩ 5 165 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12)] p228_2h p228_2 2 3 = true := by decide +kernel
theorem p228_2_runs : codes false 165 0 p228_2 = true := by decide +kernel
theorem p228_2_hard : hardAll 0 false 165 0 (p228_2h.filter fun y => Nat.blt ((165+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 228, part 3. -/
def p228_3 : Marks := [
    ([],
      [(7382785, 1971514795, 15), (7600312, 1971634854, 12), (7774415, 1971730961, 9), (8355202, 1972051672, 0)])]

def p228_3h : List Nat := []

theorem p228_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 569, byPair 0 30 0⟩ 5 165 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12)] p228_3h p228_3 3 4 = true := by decide +kernel
theorem p228_3_runs : codes false 165 0 p228_3 = true := by decide +kernel
theorem p228_3_hard : hardAll 0 false 165 0 (p228_3h.filter fun y => Nat.blt ((165+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 229, part 0. -/
def p229_0 : Marks := [
    ([],
      [(177942, 1972266726, 29), (578479, 1972709476, 23), (1328947, 1973539780, 11)])]

def p229_0h : List Nat := []

theorem p229_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 570, byPair 0 30 0⟩ 5 166 21 16 16 [(0, 16), (0, 15)] p229_0h p229_0 0 1 = true := by decide +kernel
theorem p229_0_runs : codes false 166 0 p229_0 = true := by decide +kernel
theorem p229_0_hard : hardAll 0 false 166 0 (p229_0h.filter fun y => Nat.blt ((166+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 229, part 1. -/
def p229_1 : Marks := [
    ([],
      [(3230424, 1975647450, 14), (3551702, 1976004072, 9), (3568358, 1976022564, 9), (4192045, 1976715256, 0)])]

def p229_1h : List Nat := []

theorem p229_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 570, byPair 0 30 0⟩ 5 166 21 16 16 [(0, 16), (0, 15)] p229_1h p229_1 1 2 = true := by decide +kernel
theorem p229_1_runs : codes false 166 0 p229_1 = true := by decide +kernel
theorem p229_1_hard : hardAll 0 false 166 0 (p229_1h.filter fun y => Nat.blt ((166+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 229, part 2. -/
def p229_2 : Marks := [
    ([],
      [(4424067, 1976973074, 28), (5408128, 1978067259, 13), (5553047, 1978228489, 11), (5756250, 1978454605, 8), (5840943, 1978548861, 6),
      (5916579, 1978633044, 5)])]

def p229_2h : List Nat := []

theorem p229_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 570, byPair 0 30 0⟩ 5 166 21 16 16 [(0, 16), (0, 15)] p229_2h p229_2 2 3 = true := by decide +kernel
theorem p229_2_runs : codes false 166 0 p229_2 = true := by decide +kernel
theorem p229_2_hard : hardAll 0 false 166 0 (p229_2h.filter fun y => Nat.blt ((166+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 229, part 3. -/
def p229_3 : Marks := [
    ([(22, (.cols .cell .cell))],
      [(6442993, 1979219115, 29), (6799830, 1979616558, 24), (6802076, 1979619060, 24), (7051552, 1979804246, 20), (7164411, 1979867125, 18),
      (7472977, 1980039074, 13), (7526664, 1980068995, 13), (7670574, 1980149210, 10), (8303629, 1980502186, 1)])]

def p229_3h : List Nat := []

theorem p229_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 570, byPair 0 30 0⟩ 5 166 21 16 16 [(0, 16), (0, 15)] p229_3h p229_3 3 4 = true := by decide +kernel
theorem p229_3_runs : codes false 166 0 p229_3 = true := by decide +kernel
theorem p229_3_hard : hardAll 0 false 166 0 (p229_3h.filter fun y => Nat.blt ((166+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 230, part 0. -/
def p230_0 : Marks := [
    ([],
      [(537108, 1981149008, 23), (676675, 1981304852, 21), (684435, 1981313518, 21), (966163, 1981628208, 17), (984184, 1981648342, 16),
      (1159821, 1981844602, 14), (1215755, 1981907114, 13), (1334181, 1982039484, 11), (1482860, 1982205701, 9), (1700217, 1982448759, 6)])]

def p230_0h : List Nat := []

theorem p230_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 571, byPair 0 30 0⟩ 5 167 21 16 16 [(0, 16), (0, 15)] p230_0h p230_0 0 1 = true := by decide +kernel
theorem p230_0_runs : codes false 167 0 p230_0 = true := by decide +kernel
theorem p230_0_hard : hardAll 0 false 167 0 (p230_0h.filter fun y => Nat.blt ((167+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 230, part 1. -/
def p230_1 : Marks := [
    ([],
      [(2481279, 1983322773, 26), (3195772, 1984123067, 15), (3268766, 1984204865, 14), (3271542, 1984207977, 14), (3552779, 1984523206, 9),
      (3649258, 1984631370, 8)])]

def p230_1h : List Nat := []

theorem p230_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 571, byPair 0 30 0⟩ 5 167 21 16 16 [(0, 16), (0, 15)] p230_1h p230_1 1 2 = true := by decide +kernel
theorem p230_1_runs : codes false 167 0 p230_1 = true := by decide +kernel
theorem p230_1_hard : hardAll 0 false 167 0 (p230_1h.filter fun y => Nat.blt ((167+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 230, part 2. -/
def p230_2 : Marks := [
    ([(30, (.cols .cell .cell))],
      [(4203460, 1985252925, 31), (4328831, 1985393586, 29), (4335206, 1985400739, 29), (4369352, 1985439052, 29), (4865524, 1985995949, 21),
      (4967340, 1986110262, 20), (5240885, 1986417442, 16), (5363584, 1986555256, 14), (5392114, 1986587303, 13), (5610033, 1986832115, 10),
      (5671723, 1986901429, 9), (6029870, 1987303914, 3)])]

def p230_2h : List Nat := []

theorem p230_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 571, byPair 0 30 0⟩ 5 167 21 16 16 [(0, 16), (0, 15)] p230_2h p230_2 2 3 = true := by decide +kernel
theorem p230_2_runs : codes false 167 0 p230_2 = true := by decide +kernel
theorem p230_2_hard : hardAll 0 false 167 0 (p230_2h.filter fun y => Nat.blt ((167+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 230, part 3. -/
def p230_3 : Marks := [
    ([],
      [(6670041, 1988023684, 26), (7288452, 1988409744, 16)])]

def p230_3h : List Nat := []

theorem p230_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 571, byPair 0 30 0⟩ 5 167 21 16 16 [(0, 16), (0, 15)] p230_3h p230_3 3 4 = true := by decide +kernel
theorem p230_3_runs : codes false 167 0 p230_3 = true := by decide +kernel
theorem p230_3_hard : hardAll 0 false 167 0 (p230_3h.filter fun y => Nat.blt ((167+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

end AsIf.Lgamma
