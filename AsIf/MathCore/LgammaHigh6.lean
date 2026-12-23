import AsIf.MathCore.LgammaSweep
import AsIf.MathCore.LgammaEnd

/-! Sweeps of `lgammaf`: inputs from `2^70` on. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 212, part 0. -/
def p212_0 : Marks := [
    ([(19, (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell)) .cell))],
      [(215321, 1827518585, 28), (449373, 1827949799, 25), (558988, 1828151818, 23), (1527313, 1829327374, 8), (1769759, 1829551246, 4)])]

def p212_0h : List Nat := []

theorem p212_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 552, byPair 0 30 0⟩ 5 149 21 16 16 [(0, 16), (0, 15), (0, 13), (0, 12)] p212_0h p212_0 0 1 = true := by decide +kernel
theorem p212_0_runs : codes false 149 0 p212_0 = true := by decide +kernel
theorem p212_0_hard : hardAll 0 false 149 0 (p212_0h.filter fun y => Nat.blt ((149+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 212, part 1. -/
def p212_1 : Marks := [
    ([],
      [(2729645, 1830438463, 22), (2842666, 1830543014, 20), (3221237, 1830893346, 14), (3491182, 1831143273, 10)])]

def p212_1h : List Nat := []

theorem p212_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 552, byPair 0 30 0⟩ 5 149 21 16 16 [(0, 16), (0, 15), (0, 13), (0, 12)] p212_1h p212_1 1 2 = true := by decide +kernel
theorem p212_1_runs : codes false 149 0 p212_1 = true := by decide +kernel
theorem p212_1_hard : hardAll 0 false 149 0 (p212_1h.filter fun y => Nat.blt ((149+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 212, part 2. -/
def p212_2 : Marks := [
    ([],
      [(4364257, 1831952251, 29), (4486932, 1832065995, 27), (4734914, 1832295981, 23), (5903759, 1833380968, 5), (5944707, 1833419006, 5),
      (5979019, 1833450881, 4), (5987216, 1833458496, 4)])]

def p212_2h : List Nat := []

theorem p212_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 552, byPair 0 30 0⟩ 5 149 21 16 16 [(0, 16), (0, 15), (0, 13), (0, 12)] p212_2h p212_2 2 3 = true := by decide +kernel
theorem p212_2_runs : codes false 149 0 p212_2 = true := by decide +kernel
theorem p212_2_hard : hardAll 0 false 149 0 (p212_2h.filter fun y => Nat.blt ((149+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 212, part 3. -/
def p212_3 : Marks := [
    ([],
      [(6375233, 1833819046, 30), (6673995, 1834096768, 26), (6737610, 1834155915, 25), (6746314, 1834164008, 25), (6870756, 1834279722, 23),
      (6928798, 1834333699, 22), (7245196, 1834627999, 17), (7458921, 1834826852, 14), (7522945, 1834886431, 13), (7605386, 1834963152, 11),
      (7822678, 1835165403, 8), (8023712, 1835352561, 5), (8329619, 1835637426, 0)])]

def p212_3h : List Nat := []

theorem p212_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 552, byPair 0 30 0⟩ 5 149 21 16 16 [(0, 16), (0, 15), (0, 13), (0, 12)] p212_3h p212_3 3 4 = true := by decide +kernel
theorem p212_3_runs : codes false 149 0 p212_3 = true := by decide +kernel
theorem p212_3_hard : hardAll 0 false 149 0 (p212_3h.filter fun y => Nat.blt ((149+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 213, part 0. -/
def p213_0 : Marks := [
    ([],
      [(353925, 1836351901, 26), (578649, 1836770904, 23), (617793, 1836843907, 22), (666324, 1836934424, 21), (668498, 1836938480, 21),
      (746218, 1837083455, 20), (849238, 1837190405, 19), (982712, 1837314941, 17), (1207096, 1837524366, 13), (1768241, 1838048456, 5),
      (1881372, 1838154176, 3), (1892700, 1838164763, 3)])]

def p213_0h : List Nat := []

theorem p213_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 553, byPair 0 30 0⟩ 5 150 21 16 16 [(0, 16)] p213_0h p213_0 0 1 = true := by decide +kernel
theorem p213_0_runs : codes false 150 0 p213_0 = true := by decide +kernel
theorem p213_0_hard : hardAll 0 false 150 0 (p213_0h.filter fun y => Nat.blt ((150+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 213, part 1. -/
def p213_1 : Marks := [
    ([],
      [(2388319, 1838628150, 27), (2617188, 1838842256, 24), (2806529, 1839019440, 21), (3620280, 1839781502, 8), (3929208, 1840071035, 4),
      (3978193, 1840116956, 3), (4004112, 1840141255, 2)])]

def p213_1h : List Nat := []

theorem p213_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 553, byPair 0 30 0⟩ 5 150 21 16 16 [(0, 16)] p213_1h p213_1 1 2 = true := by decide +kernel
theorem p213_1_runs : codes false 150 0 p213_1 = true := by decide +kernel
theorem p213_1_hard : hardAll 0 false 150 0 (p213_1h.filter fun y => Nat.blt ((150+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 213, part 2. -/
def p213_2 : Marks := [
    ([],
      [(4403134, 1840515444, 28), (4833648, 1840919382, 22), (4939671, 1841018894, 20), (5507396, 1841551975, 11), (5776891, 1841805154, 7),
      (5918189, 1841937929, 5), (6208981, 1842211249, 1)])]

def p213_2h : List Nat := []

theorem p213_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 553, byPair 0 30 0⟩ 5 150 21 16 16 [(0, 16)] p213_2h p213_2 2 3 = true := by decide +kernel
theorem p213_2_runs : codes false 150 0 p213_2 = true := by decide +kernel
theorem p213_2_hard : hardAll 0 false 150 0 (p213_2h.filter fun y => Nat.blt ((150+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 213, part 3. -/
def p213_3 : Marks := [
    ([(13, .cell)],
      [(6972752, 1842929556, 21), (7248097, 1843188657, 17), (7780217, 1843689600, 9), (7797569, 1843705940, 9), (8081288, 1843973153, 4),
      (8313542, 1844191952, 1)])]

def p213_3h : List Nat := []

theorem p213_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 553, byPair 0 30 0⟩ 5 150 21 16 16 [(0, 16)] p213_3h p213_3 3 4 = true := by decide +kernel
theorem p213_3_runs : codes false 150 0 p213_3 = true := by decide +kernel
theorem p213_3_hard : hardAll 0 false 150 0 (p213_3h.filter fun y => Nat.blt ((150+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 214, part 0. -/
def p214_0 : Marks := [
    ([(22, (.cols .cell .cell)), (32, (.cols .cell .cell))],
      [(6356, 1844274659, 31), (53273, 1844363078, 31), (60923, 1844377496, 31), (542903, 1845286315, 23), (587832, 1845371076, 23),
      (1018009, 1845838364, 16), (1302004, 1846106533, 12), (1569382, 1846359128, 8)])]

def p214_0h : List Nat := []

theorem p214_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 554, byPair 0 30 0⟩ 5 151 21 16 16 [(0, 16), (0, 15)] p214_0h p214_0 0 1 = true := by decide +kernel
theorem p214_0_runs : codes false 151 0 p214_0 = true := by decide +kernel
theorem p214_0_hard : hardAll 0 false 151 0 (p214_0h.filter fun y => Nat.blt ((151+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 214, part 1. -/
def p214_1 : Marks := [
    ([],
      [(2170396, 1846927320, 30), (2455203, 1847196762, 26), (2943958, 1847659420, 19), (2973072, 1847686990, 18), (2983769, 1847697120, 18),
      (3379678, 1848072153, 12), (3451030, 1848139765, 11), (3640715, 1848319540, 8), (3659234, 1848337095, 8), (3683696, 1848360283, 7),
      (3822049, 1848491444, 5), (3886606, 1848552655, 4), (3936729, 1848600182, 3)])]

def p214_1h : List Nat := []

theorem p214_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 554, byPair 0 30 0⟩ 5 151 21 16 16 [(0, 16), (0, 15)] p214_1h p214_1 1 2 = true := by decide +kernel
theorem p214_1_runs : codes false 151 0 p214_1 = true := by decide +kernel
theorem p214_1_hard : hardAll 0 false 151 0 (p214_1h.filter fun y => Nat.blt ((151+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 214, part 2. -/
def p214_2 : Marks := [
    ([],
      [(4839506, 1849456754, 22), (5255415, 1849851704, 15), (5386551, 1849976273, 13), (5405854, 1849994611, 13), (5575944, 1850156216, 10),
      (5746606, 1850318397, 8)])]

def p214_2h : List Nat := []

theorem p214_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 554, byPair 0 30 0⟩ 5 151 21 16 16 [(0, 16), (0, 15)] p214_2h p214_2 2 3 = true := by decide +kernel
theorem p214_2_runs : codes false 151 0 p214_2 = true := by decide +kernel
theorem p214_2_hard : hardAll 0 false 151 0 (p214_2h.filter fun y => Nat.blt ((151+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 214, part 3. -/
def p214_3 : Marks := [
    ([],
      [(6400492, 1850940082, 30), (6710316, 1851234809, 25), (7013495, 1851523310, 20), (7556438, 1852040198, 12), (7731404, 1852206831, 10),
      (8113896, 1852571207, 4), (8157959, 1852613192, 3)])]

def p214_3h : List Nat := []

theorem p214_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 554, byPair 0 30 0⟩ 5 151 21 16 16 [(0, 16), (0, 15)] p214_3h p214_3 3 4 = true := by decide +kernel
theorem p214_3_runs : codes false 151 0 p214_3 = true := by decide +kernel
theorem p214_3_hard : hardAll 0 false 151 0 (p214_3h.filter fun y => Nat.blt ((151+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

end AsIf.Lgamma
