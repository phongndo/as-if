import AsIf.MathCore.LgammaSweep
import AsIf.MathCore.LgammaEnd

/-! Sweeps of `lgammaf`: inputs from `2^70` on. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 209, part 0. -/
def p209_0 : Marks := [
    ([(14, (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell))],
      [(60122, 1801517913, 31), (74230, 1801542975, 30), (218544, 1801799382, 28), (366987, 1802063204, 26), (402777, 1802126824, 25),
      (459809, 1802228213, 24), (593847, 1802466546, 22), (598629, 1802475049, 22), (828440, 1802883824, 19), (923589, 1803053121, 17),
      (1000030, 1803189155, 16), (1103433, 1803373200, 15), (1141712, 1803441341, 14), (1197216, 1803540152, 13), (1223243, 1803568605, 13),
      (1292901, 1803630621, 12), (1507489, 1803821712, 8), (1872563, 1804146979, 3)])]

def p209_0h : List Nat := []

theorem p209_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 549, byPair 0 30 0⟩ 5 146 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12)] p209_0h p209_0 0 1 = true := by decide +kernel
theorem p209_0_runs : codes false 146 0 p209_0 = true := by decide +kernel
theorem p209_0_hard : hardAll 0 false 146 0 (p209_0h.filter fun y => Nat.blt ((146+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 209, part 1. -/
def p209_1 : Marks := [
    ([(18, (.cols .cell .cell))],
      [(2190180, 1804430129, 30), (2266429, 1804498126, 29), (2835564, 1805005932, 20), (3507409, 1805605959, 10), (3670894, 1805752059, 7),
      (3720300, 1805796219, 7), (3854666, 1805916331, 5), (4192440, 1806218374, 0)])]

def p209_1h : List Nat := []

theorem p209_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 549, byPair 0 30 0⟩ 5 146 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12)] p209_1h p209_1 1 2 = true := by decide +kernel
theorem p209_1_runs : codes false 146 0 p209_1 = true := by decide +kernel
theorem p209_1_hard : hardAll 0 false 146 0 (p209_1h.filter fun y => Nat.blt ((146+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 209, part 2. -/
def p209_2 : Marks := [
    ([],
      [(4354635, 1806363461, 29), (4411595, 1806414422, 28), (4690965, 1806664420, 24), (4734171, 1806703092, 23), (5233014, 1807149746, 16),
      (5304632, 1807213895, 15), (6139588, 1807962199, 2), (6250052, 1808061256, 0)])]

def p209_2h : List Nat := []

theorem p209_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 549, byPair 0 30 0⟩ 5 146 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12)] p209_2h p209_2 2 3 = true := by decide +kernel
theorem p209_2_runs : codes false 146 0 p209_2 = true := by decide +kernel
theorem p209_2_hard : hardAll 0 false 146 0 (p209_2h.filter fun y => Nat.blt ((146+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 209, part 3. -/
def p209_3 : Marks := [
    ([],
      [(6377348, 1808175423, 30), (6460055, 1808249609, 29), (6586021, 1808362610, 27), (7332726, 1809032802, 16), (7916407, 1809557063, 7),
      (8076110, 1809700565, 4), (8134201, 1809752769, 3), (8148050, 1809765215, 3), (8368393, 1809963260, 0)])]

def p209_3h : List Nat := []

theorem p209_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 549, byPair 0 30 0⟩ 5 146 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12)] p209_3h p209_3 3 4 = true := by decide +kernel
theorem p209_3_runs : codes false 146 0 p209_3 = true := by decide +kernel
theorem p209_3_hard : hardAll 0 false 146 0 (p209_3h.filter fun y => Nat.blt ((146+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 210, part 0. -/
def p210_0 : Marks := [
    ([(16, (.cols .cell (.cols .cell (.cols .cell .cell))))],
      [(17374, 1810012668, 31), (62864, 1810094458, 31), (89099, 1810141632, 30), (389583, 1810682122, 26), (491847, 1810866140, 24),
      (600335, 1811061400, 22), (623766, 1811103576, 22), (720376, 1811277499, 21), (973579, 1811733481, 17), (1667125, 1812461432, 6)])]

def p210_0h : List Nat := [1400415]

theorem p210_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 550, byPair 0 30 0⟩ 5 147 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p210_0h p210_0 0 1 = true := by decide +kernel
theorem p210_0_runs : codes false 147 0 p210_0 = true := by decide +kernel
theorem p210_0_hard : hardAll 0 false 147 0 (p210_0h.filter fun y => Nat.blt ((147+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 210, part 1. -/
def p210_1 : Marks := [
    ([(20, (.cols .cell .cell))],
      [(3108374, 1813762632, 16), (3141476, 1813792551, 16), (3857281, 1814439905, 5), (4025886, 1814592483, 2)])]

def p210_1h : List Nat := []

theorem p210_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 550, byPair 0 30 0⟩ 5 147 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p210_1h p210_1 1 2 = true := by decide +kernel
theorem p210_1_runs : codes false 147 0 p210_1 = true := by decide +kernel
theorem p210_1_hard : hardAll 0 false 147 0 (p210_1h.filter fun y => Nat.blt ((147+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 210, part 2. -/
def p210_2 : Marks := [
    ([],
      [(4419541, 1814948856, 28), (4672752, 1815178187, 24), (4709508, 1815211484, 24), (4738011, 1815237305, 23), (4901032, 1815385005, 21)])]

def p210_2h : List Nat := []

theorem p210_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 550, byPair 0 30 0⟩ 5 147 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p210_2h p210_2 2 3 = true := by decide +kernel
theorem p210_2_runs : codes false 147 0 p210_2 = true := by decide +kernel
theorem p210_2_hard : hardAll 0 false 147 0 (p210_2h.filter fun y => Nat.blt ((147+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 210, part 3. -/
def p210_3 : Marks := [
    ([],
      [(6335235, 1816685725, 31), (6437284, 1816778362, 29), (6535010, 1816867084, 28), (6677968, 1816996890, 26), (6812811, 1817119347, 24),
      (7073044, 1817355729, 20), (7302890, 1817564567, 16), (7514098, 1817756516, 13), (7863442, 1818074101, 8), (7936855, 1818140854, 6)])]

def p210_3h : List Nat := []

theorem p210_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 550, byPair 0 30 0⟩ 5 147 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p210_3h p210_3 3 4 = true := by decide +kernel
theorem p210_3_runs : codes false 147 0 p210_3 = true := by decide +kernel
theorem p210_3_hard : hardAll 0 false 147 0 (p210_3h.filter fun y => Nat.blt ((147+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 211, part 0. -/
def p211_0 : Marks := [
    ([],
      [(124888, 1818779008, 30), (299610, 1819097052, 27), (569066, 1819587755, 23), (670872, 1819773220, 21), (730215, 1819881343, 20),
      (783334, 1819978138, 20), (1026455, 1820374606, 16), (2014820, 1821276344, 1)])]

def p211_0h : List Nat := []

theorem p211_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 551, byPair 0 30 0⟩ 5 148 21 16 16 [(0, 16), (0, 15)] p211_0h p211_0 0 1 = true := by decide +kernel
theorem p211_0_runs : codes false 148 0 p211_0 = true := by decide +kernel
theorem p211_0_hard : hardAll 0 false 148 0 (p211_0h.filter fun y => Nat.blt ((148+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 211, part 1. -/
def p211_1 : Marks := [
    ([],
      [(3194559, 1822354594, 15), (3344003, 1822491320, 12), (3504258, 1822637970, 10), (3510568, 1822643744, 10), (3718161, 1822833766, 7)])]

def p211_1h : List Nat := [3294306]

theorem p211_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 551, byPair 0 30 0⟩ 5 148 21 16 16 [(0, 16), (0, 15)] p211_1h p211_1 1 2 = true := by decide +kernel
theorem p211_1_runs : codes false 148 0 p211_1 = true := by decide +kernel
theorem p211_1_hard : hardAll 0 false 148 0 (p211_1h.filter fun y => Nat.blt ((148+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 211, part 2. -/
def p211_2 : Marks := [
    ([(6, (.cols .cell .cell))],
      [(5819608, 1824760314, 7)])]

def p211_2h : List Nat := []

theorem p211_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 551, byPair 0 30 0⟩ 5 148 21 16 16 [(0, 16), (0, 15)] p211_2h p211_2 2 3 = true := by decide +kernel
theorem p211_2_runs : codes false 148 0 p211_2 = true := by decide +kernel
theorem p211_2_hard : hardAll 0 false 148 0 (p211_2h.filter fun y => Nat.blt ((148+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 211, part 3. -/
def p211_3 : Marks := [
    ([(22, (.cols .cell .cell))],
      [(6608825, 1825485142, 27), (6675063, 1825546006, 26), (6753971, 1825618518, 24), (7572462, 1826371038, 12), (7774073, 1826556501, 9)])]

def p211_3h : List Nat := []

theorem p211_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 551, byPair 0 30 0⟩ 5 148 21 16 16 [(0, 16), (0, 15)] p211_3h p211_3 3 4 = true := by decide +kernel
theorem p211_3_runs : codes false 148 0 p211_3 = true := by decide +kernel
theorem p211_3_hard : hardAll 0 false 148 0 (p211_3h.filter fun y => Nat.blt ((148+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

end AsIf.Lgamma
