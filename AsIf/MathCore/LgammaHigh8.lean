import AsIf.MathCore.LgammaSweep
import AsIf.MathCore.LgammaEnd

/-! Sweeps of `lgammaf`: inputs from `2^70` on. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 219, part 0. -/
def p219_0 : Marks := [
    ([],
      [(97414, 1887308386, 30), (701805, 1887975246, 21), (1013758, 1888286549, 16), (1317913, 1888590227, 11), (1585120, 1888857138, 7),
      (1752120, 1889024010, 5), (1901348, 1889173160, 2), (1921683, 1889193488, 2), (1968376, 1889240164, 1)])]

def p219_0h : List Nat := []

theorem p219_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 559, byPair 0 30 0⟩ 5 156 21 16 16 [(0, 16)] p219_0h p219_0 0 1 = true := by decide +kernel
theorem p219_0_runs : codes false 156 0 p219_0 = true := by decide +kernel
theorem p219_0_hard : hardAll 0 false 156 0 (p219_0h.filter fun y => Nat.blt ((156+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 219, part 1. -/
def p219_1 : Marks := [
    ([],
      [(2497426, 1889769259, 25), (3022428, 1890294704, 17), (3992653, 1891266726, 3)])]

def p219_1h : List Nat := []

theorem p219_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 559, byPair 0 30 0⟩ 5 156 21 16 16 [(0, 16)] p219_1h p219_1 1 2 = true := by decide +kernel
theorem p219_1_runs : codes false 156 0 p219_1 = true := by decide +kernel
theorem p219_1_hard : hardAll 0 false 156 0 (p219_1h.filter fun y => Nat.blt ((156+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 219, part 2. -/
def p219_2 : Marks := [
    ([],
      [(4516510, 1891792054, 27), (4582765, 1891858520, 26), (4595819, 1891871615, 25), (4728947, 1892005184, 23), (4844206, 1892120841, 22),
      (4945024, 1892222020, 20), (5675283, 1892955243, 9)])]

def p219_2h : List Nat := []

theorem p219_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 559, byPair 0 30 0⟩ 5 156 21 16 16 [(0, 16)] p219_2h p219_2 2 3 = true := by decide +kernel
theorem p219_2_runs : codes false 156 0 p219_2 = true := by decide +kernel
theorem p219_2_hard : hardAll 0 false 156 0 (p219_2h.filter fun y => Nat.blt ((156+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 219, part 3. -/
def p219_3 : Marks := [
    ([],
      [(7482811, 1894772599, 13), (7710649, 1895001911, 10), (7936961, 1895229738, 6), (8015172, 1895308485, 5), (8087796, 1895381610, 4),
      (8216512, 1895511228, 2)])]

def p219_3h : List Nat := []

theorem p219_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 559, byPair 0 30 0⟩ 5 156 21 16 16 [(0, 16)] p219_3h p219_3 3 4 = true := by decide +kernel
theorem p219_3_runs : codes false 156 0 p219_3 = true := by decide +kernel
theorem p219_3_hard : hardAll 0 false 156 0 (p219_3h.filter fun y => Nat.blt ((156+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 220, part 0. -/
def p220_0 : Marks := [
    ([(30, (.cols .cell .cell)), (31, (.cols (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell) .cell) (.cols .cell .cell)))],
      [(253260, 1896010131, 28), (275556, 1896032600, 27), (448198, 1896206603, 25), (774689, 1896535813, 20), (967778, 1896730597, 17),
      (1061856, 1896825522, 15), (1103931, 1896867981, 15), (1355467, 1897121873, 11), (1402306, 1897169163, 10), (1404172, 1897171046, 10),
      (1730365, 1897500470, 5), (1761297, 1897531718, 5)])]

def p220_0h : List Nat := []

theorem p220_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 561, byPair 0 30 0⟩ 5 157 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12), (0, 11), (0, 10), (0, 9)] p220_0h p220_0 0 1 = true := by decide +kernel
theorem p220_0_runs : codes false 157 0 p220_0 = true := by decide +kernel
theorem p220_0_hard : hardAll 0 false 157 0 (p220_0h.filter fun y => Nat.blt ((157+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 220, part 1. -/
def p220_1 : Marks := [
    ([],
      [(2193548, 1897968522, 30), (2867674, 1898650298, 20), (3000605, 1898784813, 18)])]

def p220_1h : List Nat := []

theorem p220_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 561, byPair 0 30 0⟩ 5 157 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12), (0, 11), (0, 10), (0, 9)] p220_1h p220_1 1 2 = true := by decide +kernel
theorem p220_1_runs : codes false 157 0 p220_1 = true := by decide +kernel
theorem p220_1_hard : hardAll 0 false 157 0 (p220_1h.filter fun y => Nat.blt ((157+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 220, part 2. -/
def p220_2 : Marks := [
    ([],
      [(4322468, 1900123703, 30), (4365451, 1900167276, 29), (4930095, 1900739892, 20), (5205258, 1901019075, 16), (5503666, 1901321943, 12),
      (5566978, 1901386214, 11), (5922118, 1901746816, 5), (6007894, 1901833931, 4), (6258402, 1902088399, 0)])]

def p220_2h : List Nat := []

theorem p220_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 561, byPair 0 30 0⟩ 5 157 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12), (0, 11), (0, 10), (0, 9)] p220_2h p220_2 2 3 = true := by decide +kernel
theorem p220_2_runs : codes false 157 0 p220_2 = true := by decide +kernel
theorem p220_2_hard : hardAll 0 false 157 0 (p220_2h.filter fun y => Nat.blt ((157+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 220, part 3. -/
def p220_3 : Marks := [
    ([(1, (.cols (.cols .cell (.cols .cell (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell))) .cell))],
      [(6678263, 1902515044, 26), (6731714, 1902569373, 25), (7373456, 1903221872, 15), (7433639, 1903283084, 14), (7446758, 1903296429, 14),
      (8154311, 1904016364, 3), (8257058, 1904120950, 2), (8317508, 1904182485, 1)])]

def p220_3h : List Nat := []

theorem p220_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 561, byPair 0 30 0⟩ 5 157 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12), (0, 11), (0, 10), (0, 9)] p220_3h p220_3 3 4 = true := by decide +kernel
theorem p220_3_runs : codes false 157 0 p220_3 = true := by decide +kernel
theorem p220_3_hard : hardAll 0 false 157 0 (p220_3h.filter fun y => Nat.blt ((157+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 221, part 0. -/
def p221_0 : Marks := [
    ([(10, (.cols .cell .cell)), (32, (.cols .cell .cell))],
      [(41269, 1904276458, 31), (459988, 1904702931, 24), (554365, 1904799098, 23), (592128, 1904837583, 22), (1097315, 1905352649, 15),
      (1431442, 1905693544, 10), (1902986, 1906174938, 2), (2033179, 1906307911, 0)])]

def p221_0h : List Nat := []

theorem p221_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 562, byPair 0 30 0⟩ 5 158 21 16 16 [(0, 16), (0, 15), (0, 14)] p221_0h p221_0 0 1 = true := by decide +kernel
theorem p221_0_runs : codes false 158 0 p221_0 = true := by decide +kernel
theorem p221_0_hard : hardAll 0 false 158 0 (p221_0h.filter fun y => Nat.blt ((158+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 221, part 1. -/
def p221_1 : Marks := [
    ([],
      [(2198884, 1906477192, 30), (2216111, 1906494793, 30), (2709972, 1906999559, 22), (2715231, 1907004935, 22), (2826247, 1907118452, 20),
      (2940332, 1907235124, 19), (2953335, 1907248422, 18), (2970364, 1907265839, 18), (3340415, 1907644419, 13), (4077351, 1908398879, 1)])]

def p221_1h : List Nat := []

theorem p221_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 562, byPair 0 30 0⟩ 5 158 21 16 16 [(0, 16), (0, 15), (0, 14)] p221_1h p221_1 1 2 = true := by decide +kernel
theorem p221_1_runs : codes false 158 0 p221_1 = true := by decide +kernel
theorem p221_1_hard : hardAll 0 false 158 0 (p221_1h.filter fun y => Nat.blt ((158+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 221, part 2. -/
def p221_2 : Marks := [
    ([],
      [(4237724, 1908563157, 31), (4395223, 1908724522, 28), (4666272, 1909002294, 24), (4702723, 1909039656, 24), (4969326, 1909312971, 20),
      (5318461, 1909671020, 14), (5799285, 1910164347, 7)])]

def p221_2h : List Nat := []

theorem p221_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 562, byPair 0 30 0⟩ 5 158 21 16 16 [(0, 16), (0, 15), (0, 14)] p221_2h p221_2 2 3 = true := by decide +kernel
theorem p221_2_runs : codes false 158 0 p221_2 = true := by decide +kernel
theorem p221_2_hard : hardAll 0 false 158 0 (p221_2h.filter fun y => Nat.blt ((158+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 221, part 3. -/
def p221_3 : Marks := [
    ([(3, (.cols (.cols .cell .cell) .cell))],
      [(6853072, 1911246414, 23), (6911787, 1911306739, 22), (7342350, 1911749216, 15), (7511401, 1911922994, 13), (7574786, 1911988159, 12)])]

def p221_3h : List Nat := []

theorem p221_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 562, byPair 0 30 0⟩ 5 158 21 16 16 [(0, 16), (0, 15), (0, 14)] p221_3h p221_3 3 4 = true := by decide +kernel
theorem p221_3_runs : codes false 158 0 p221_3 = true := by decide +kernel
theorem p221_3_hard : hardAll 0 false 158 0 (p221_3h.filter fun y => Nat.blt ((158+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

end AsIf.Lgamma
