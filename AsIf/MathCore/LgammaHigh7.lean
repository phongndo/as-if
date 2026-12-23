import AsIf.MathCore.LgammaSweep
import AsIf.MathCore.LgammaEnd

/-! Sweeps of `lgammaf`: inputs from `2^70` on. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 215, part 0. -/
def p215_0 : Marks := [
    ([(24, (.cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))) (.cols (.cols (.cols .cell .cell) .cell) .cell)))],
      [(489957, 1853767365, 24), (812241, 1854132404, 19), (1010447, 1854321629, 16), (1440353, 1854732278, 10), (1894160, 1855166076, 3)])]

def p215_0h : List Nat := []

theorem p215_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 555, byPair 0 30 0⟩ 5 152 21 16 16 [(0, 16), (0, 14), (0, 13), (0, 12), (0, 11)] p215_0h p215_0 0 1 = true := by decide +kernel
theorem p215_0_runs : codes false 152 0 p215_0 = true := by decide +kernel
theorem p215_0_hard : hardAll 0 false 152 0 (p215_0h.filter fun y => Nat.blt ((152+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 215, part 1. -/
def p215_1 : Marks := [
    ([],
      [(2693407, 1855930836, 22), (3687120, 1856882921, 7), (3857571, 1857046364, 5), (3942856, 1857128156, 3), (4044991, 1857226120, 2)])]

def p215_1h : List Nat := []

theorem p215_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 555, byPair 0 30 0⟩ 5 152 21 16 16 [(0, 16), (0, 14), (0, 13), (0, 12), (0, 11)] p215_1h p215_1 1 2 = true := by decide +kernel
theorem p215_1_runs : codes false 152 0 p215_1 = true := by decide +kernel
theorem p215_1_hard : hardAll 0 false 152 0 (p215_1h.filter fun y => Nat.blt ((152+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 215, part 2. -/
def p215_2 : Marks := [
    ([],
      [(4963234, 1858107440, 20), (5649149, 1858766421, 9), (5709570, 1858824496, 8), (6120715, 1859219776, 2)])]

def p215_2h : List Nat := []

theorem p215_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 555, byPair 0 30 0⟩ 5 152 21 16 16 [(0, 16), (0, 14), (0, 13), (0, 12), (0, 11)] p215_2h p215_2 2 3 = true := by decide +kernel
theorem p215_2_runs : codes false 152 0 p215_2 = true := by decide +kernel
theorem p215_2_hard : hardAll 0 false 152 0 (p215_2h.filter fun y => Nat.blt ((152+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 215, part 3. -/
def p215_3 : Marks := [
    ([],
      [(7180894, 1860239876, 18), (7250848, 1860307226, 17)])]

def p215_3h : List Nat := []

theorem p215_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 555, byPair 0 30 0⟩ 5 152 21 16 16 [(0, 16), (0, 14), (0, 13), (0, 12), (0, 11)] p215_3h p215_3 3 4 = true := by decide +kernel
theorem p215_3_runs : codes false 152 0 p215_3 = true := by decide +kernel
theorem p215_3_hard : hardAll 0 false 152 0 (p215_3h.filter fun y => Nat.blt ((152+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 216, part 0. -/
def p216_0 : Marks := [
    ([(26, (.cols .cell .cell))],
      [(10141, 1861422855, 31), (95502, 1861587433, 30), (132764, 1861659282, 29), (574979, 1862391668, 23), (1351086, 1863141079, 11),
      (1686802, 1863465551, 6)])]

def p216_0h : List Nat := []

theorem p216_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 556, byPair 0 30 0⟩ 5 153 21 16 16 [(0, 16), (0, 15)] p216_0h p216_0 0 1 = true := by decide +kernel
theorem p216_0_runs : codes false 153 0 p216_0 = true := by decide +kernel
theorem p216_0_hard : hardAll 0 false 153 0 (p216_0h.filter fun y => Nat.blt ((153+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 216, part 1. -/
def p216_1 : Marks := [
    ([],
      [(2162981, 1863926079, 30), (2295192, 1864054005, 28), (2394849, 1864150449, 27), (3210896, 1864940716, 15), (3971038, 1865677653, 3),
      (4014258, 1865719577, 2), (4176640, 1865877107, 0)])]

def p216_1h : List Nat := []

theorem p216_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 556, byPair 0 30 0⟩ 5 153 21 16 16 [(0, 16), (0, 15)] p216_1h p216_1 1 2 = true := by decide +kernel
theorem p216_1_runs : codes false 153 0 p216_1 = true := by decide +kernel
theorem p216_1_hard : hardAll 0 false 153 0 (p216_1h.filter fun y => Nat.blt ((153+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 216, part 2. -/
def p216_2 : Marks := [
    ([],
      [(4349667, 1866044999, 29), (4413543, 1866106989, 28), (4499156, 1866190082, 27), (4672939, 1866358778, 24), (4750014, 1866433608, 23),
      (5262756, 1866931592, 15), (5695073, 1867351702, 9), (5900036, 1867550950, 5), (6190336, 1867833233, 1)])]

def p216_2h : List Nat := []

theorem p216_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 556, byPair 0 30 0⟩ 5 153 21 16 16 [(0, 16), (0, 15)] p216_2h p216_2 2 3 = true := by decide +kernel
theorem p216_2_runs : codes false 153 0 p216_2 = true := by decide +kernel
theorem p216_2_hard : hardAll 0 false 153 0 (p216_2h.filter fun y => Nat.blt ((153+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 216, part 3. -/
def p216_3 : Marks := [
    ([],
      [(6420934, 1868057529, 30), (7001453, 1868622427, 21), (7668516, 1869271961, 10), (7757537, 1869358677, 9), (7953295, 1869549390, 6),
      (7975234, 1869570766, 6)])]

def p216_3h : List Nat := []

theorem p216_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 556, byPair 0 30 0⟩ 5 153 21 16 16 [(0, 16), (0, 15)] p216_3h p216_3 3 4 = true := by decide +kernel
theorem p216_3_runs : codes false 153 0 p216_3 = true := by decide +kernel
theorem p216_3_hard : hardAll 0 false 153 0 (p216_3h.filter fun y => Nat.blt ((153+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 217, part 0. -/
def p217_0 : Marks := [
    ([(26, (.cols .cell .cell))],
      [(174303, 1870313474, 29), (221054, 1870404648, 28), (331656, 1870620376, 26), (565507, 1870868114, 23), (642320, 1870943070, 22),
      (678952, 1870978819, 21), (786997, 1871084277, 19), (1165630, 1871453995, 14), (1837140, 1872110267, 3), (1840253, 1872113311, 3)])]

def p217_0h : List Nat := []

theorem p217_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 557, byPair 0 30 0⟩ 5 154 21 16 16 [(0, 16), (0, 15)] p217_0h p217_0 0 1 = true := by decide +kernel
theorem p217_0_runs : codes false 154 0 p217_0 = true := by decide +kernel
theorem p217_0_hard : hardAll 0 false 154 0 (p217_0h.filter fun y => Nat.blt ((154+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 217, part 1. -/
def p217_1 : Marks := [
    ([],
      [(2169588, 1872435429, 30), (2393041, 1872654077, 27), (2436497, 1872696608, 26), (2870193, 1873121209, 20), (3502175, 1873740405, 10),
      (4018504, 1874246678, 2)])]

def p217_1h : List Nat := []

theorem p217_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 557, byPair 0 30 0⟩ 5 154 21 16 16 [(0, 16), (0, 15)] p217_1h p217_1 1 2 = true := by decide +kernel
theorem p217_1_runs : codes false 154 0 p217_1 = true := by decide +kernel
theorem p217_1_hard : hardAll 0 false 154 0 (p217_1h.filter fun y => Nat.blt ((154+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 217, part 2. -/
def p217_2 : Marks := [
    ([],
      [(4916484, 1875127960, 20), (5134759, 1875342323, 17), (5339937, 1875543873, 14), (5481203, 1875682669, 12), (5645359, 1875843983, 9),
      (6189383, 1876378800, 1)])]

def p217_2h : List Nat := []

theorem p217_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 557, byPair 0 30 0⟩ 5 154 21 16 16 [(0, 16), (0, 15)] p217_2h p217_2 2 3 = true := by decide +kernel
theorem p217_2_runs : codes false 154 0 p217_2 = true := by decide +kernel
theorem p217_2_hard : hardAll 0 false 154 0 (p217_2h.filter fun y => Nat.blt ((154+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 217, part 3. -/
def p217_3 : Marks := [
    ([],
      [(6428361, 1876613835, 29), (7675230, 1877841087, 10), (7860443, 1878023519, 8), (8383452, 1878538848, 0)])]

def p217_3h : List Nat := []

theorem p217_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 557, byPair 0 30 0⟩ 5 154 21 16 16 [(0, 16), (0, 15)] p217_3h p217_3 3 4 = true := by decide +kernel
theorem p217_3_runs : codes false 154 0 p217_3 = true := by decide +kernel
theorem p217_3_hard : hardAll 0 false 154 0 (p217_3h.filter fun y => Nat.blt ((154+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 218, part 0. -/
def p218_0 : Marks := [
    ([(28, (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell)), (29, (.cols .cell .cell))],
      [(99574, 1878740222, 30), (142509, 1878824873, 29), (434572, 1879224535, 25), (443887, 1879233723, 25), (1297388, 1880076219, 12),
      (1658067, 1880432606, 6), (1742674, 1880516237, 5)])]

def p218_0h : List Nat := []

theorem p218_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 558, byPair 0 30 0⟩ 5 155 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12)] p218_0h p218_0 0 1 = true := by decide +kernel
theorem p218_0_runs : codes false 155 0 p218_0 = true := by decide +kernel
theorem p218_0_hard : hardAll 0 false 155 0 (p218_0h.filter fun y => Nat.blt ((155+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 218, part 1. -/
def p218_1 : Marks := [
    ([],
      [(2118347, 1880887703, 31), (2311656, 1881078930, 28), (2429846, 1881195875, 26), (2459553, 1881225272, 26), (2797911, 1881560188, 21),
      (2838494, 1881600368, 20), (3713007, 1882466763, 7)])]

def p218_1h : List Nat := []

theorem p218_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 558, byPair 0 30 0⟩ 5 155 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12)] p218_1h p218_1 1 2 = true := by decide +kernel
theorem p218_1_runs : codes false 155 0 p218_1 = true := by decide +kernel
theorem p218_1_hard : hardAll 0 false 155 0 (p218_1h.filter fun y => Nat.blt ((155+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 218, part 2. -/
def p218_2 : Marks := [
    ([],
      [(5313117, 1884054527, 14), (5380162, 1884121121, 13), (5608987, 1884348446, 10), (5861243, 1884599114, 6), (6238748, 1884974375, 0)])]

def p218_2h : List Nat := []

theorem p218_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 558, byPair 0 30 0⟩ 5 155 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12)] p218_2h p218_2 2 3 = true := by decide +kernel
theorem p218_2_runs : codes false 155 0 p218_2 = true := by decide +kernel
theorem p218_2_hard : hardAll 0 false 155 0 (p218_2h.filter fun y => Nat.blt ((155+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 218, part 3. -/
def p218_3 : Marks := [
    ([],
      [(6494282, 1885228476, 28), (6584408, 1885318113, 27), (7271508, 1886001759, 17), (7325695, 1886055695, 16), (7616782, 1886345478, 11),
      (7805231, 1886533126, 8), (7814630, 1886542487, 8), (8004584, 1886731670, 5)])]

def p218_3h : List Nat := []

theorem p218_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 558, byPair 0 30 0⟩ 5 155 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12)] p218_3h p218_3 3 4 = true := by decide +kernel
theorem p218_3_runs : codes false 155 0 p218_3 = true := by decide +kernel
theorem p218_3_hard : hardAll 0 false 155 0 (p218_3h.filter fun y => Nat.blt ((155+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

end AsIf.Lgamma
