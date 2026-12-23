import AsIf.MathCore.LgammaSweep
import AsIf.MathCore.LgammaEnd

/-! Sweeps of `lgammaf`: inputs from `2^70` on. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 241, part 0. -/
def p241_0 : Marks := [
    ([],
      [(199164, 2074069583, 28), (201453, 2074072410, 28), (273893, 2074161882, 27), (737652, 2074734894, 20), (859771, 2074885844, 18)])]

def p241_0h : List Nat := []

theorem p241_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 582, byPair 0 30 0⟩ 5 178 21 16 16 [(0, 16), (0, 15)] p241_0h p241_0 0 1 = true := by decide +kernel
theorem p241_0_runs : codes false 178 0 p241_0 = true := by decide +kernel
theorem p241_0_hard : hardAll 0 false 178 0 (p241_0h.filter fun y => Nat.blt ((178+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 241, part 1. -/
def p241_1 : Marks := [
    ([(26, (.cols .cell .cell))],
      [(2101334, 2076421903, 31), (2748071, 2077222973, 22), (3451966, 2078095506, 11), (3557745, 2078226685, 9), (3705696, 2078410187, 7),
      (3771063, 2078491271, 6), (3828600, 2078562645, 5), (4013055, 2078791492, 2)])]

def p241_1h : List Nat := []

theorem p241_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 582, byPair 0 30 0⟩ 5 178 21 16 16 [(0, 16), (0, 15)] p241_1h p241_1 1 2 = true := by decide +kernel
theorem p241_1_runs : codes false 178 0 p241_1 = true := by decide +kernel
theorem p241_1_hard : hardAll 0 false 178 0 (p241_1h.filter fun y => Nat.blt ((178+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 241, part 2. -/
def p241_2 : Marks := [
    ([(15, (.cols .cell .cell))],
      [(4315923, 2079167341, 30), (4581272, 2079496722, 26), (6219247, 2080953284, 1), (6256004, 2080976134, 0)])]

def p241_2h : List Nat := []

theorem p241_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 582, byPair 0 30 0⟩ 5 178 21 16 16 [(0, 16), (0, 15)] p241_2h p241_2 2 3 = true := by decide +kernel
theorem p241_2_runs : codes false 178 0 p241_2 = true := by decide +kernel
theorem p241_2_hard : hardAll 0 false 178 0 (p241_2h.filter fun y => Nat.blt ((178+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 241, part 3. -/
def p241_3 : Marks := [
    ([],
      [(6354054, 2081037094, 31), (6671609, 2081234556, 26), (6673791, 2081235914, 26), (6704017, 2081254712, 25), (6823087, 2081328768, 23),
      (7134650, 2081522580, 19), (8008868, 2082066656, 5), (8038384, 2082085033, 5), (8217700, 2082196680, 2)])]

def p241_3h : List Nat := []

theorem p241_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 582, byPair 0 30 0⟩ 5 178 21 16 16 [(0, 16), (0, 15)] p241_3h p241_3 3 4 = true := by decide +kernel
theorem p241_3_runs : codes false 178 0 p241_3 = true := by decide +kernel
theorem p241_3_hard : hardAll 0 false 178 0 (p241_3h.filter fun y => Nat.blt ((178+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 242, part 0. -/
def p242_0 : Marks := [
    ([],
      [(540733, 2082976854, 23), (729746, 2083212485, 20), (1011622, 2083563997, 16), (1143860, 2083728948, 14), (1200109, 2083799122, 13),
      (1465760, 2084130602, 9), (1652980, 2084364283, 6), (1713196, 2084439453, 5), (1747572, 2084482369, 5), (2052311, 2084862894, 0)])]

def p242_0h : List Nat := []

theorem p242_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 583, byPair 0 30 0⟩ 5 179 21 16 16 [(0, 16)] p242_0h p242_0 0 1 = true := by decide +kernel
theorem p242_0_runs : codes false 179 0 p242_0 = true := by decide +kernel
theorem p242_0_hard : hardAll 0 false 179 0 (p242_0h.filter fun y => Nat.blt ((179+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 242, part 1. -/
def p242_1 : Marks := [
    ([],
      [(2229781, 2085084563, 29), (3697267, 2086919236, 7), (4024341, 2087328540, 2), (4189124, 2087534803, 0)])]

def p242_1h : List Nat := []

theorem p242_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 583, byPair 0 30 0⟩ 5 179 21 16 16 [(0, 16)] p242_1h p242_1 1 2 = true := by decide +kernel
theorem p242_1_runs : codes false 179 0 p242_1 = true := by decide +kernel
theorem p242_1_hard : hardAll 0 false 179 0 (p242_1h.filter fun y => Nat.blt ((179+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 242, part 2. -/
def p242_2 : Marks := [
    ([],
      [(4385251, 2087780344, 29), (4442041, 2087851452, 28), (5812120, 2089165739, 7), (5876161, 2089205885, 6)])]

def p242_2h : List Nat := []

theorem p242_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 583, byPair 0 30 0⟩ 5 179 21 16 16 [(0, 16)] p242_2h p242_2 2 3 = true := by decide +kernel
theorem p242_2_runs : codes false 179 0 p242_2 = true := by decide +kernel
theorem p242_2_hard : hardAll 0 false 179 0 (p242_2h.filter fun y => Nat.blt ((179+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 242, part 3. -/
def p242_3 : Marks := [
    ([],
      [(6766137, 2089764021, 24), (6772567, 2089768054, 24), (8043832, 2090566017, 5)])]

def p242_3h : List Nat := []

theorem p242_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 583, byPair 0 30 0⟩ 5 179 21 16 16 [(0, 16)] p242_3h p242_3 3 4 = true := by decide +kernel
theorem p242_3_runs : codes false 179 0 p242_3 = true := by decide +kernel
theorem p242_3_hard : hardAll 0 false 179 0 (p242_3h.filter fun y => Nat.blt ((179+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 243, part 0. -/
def p243_0 : Marks := [
    ([],
      [(88942, 2090894314, 30), (294313, 2091152399, 27), (721301, 2091689229, 20), (1342698, 2092471032, 11), (1421666, 2092570431, 10),
      (1431628, 2092582971, 10), (1630297, 2092833085, 7), (1693117, 2092912184, 6)])]

def p243_0h : List Nat := [490805]

theorem p243_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 584, byPair 0 30 0⟩ 5 180 21 16 16 [(0, 16), (0, 15)] p243_0h p243_0 0 1 = true := by decide +kernel
theorem p243_0_runs : codes false 180 0 p243_0 = true := by decide +kernel
theorem p243_0_hard : hardAll 0 false 180 0 (p243_0h.filter fun y => Nat.blt ((180+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 243, part 1. -/
def p243_1 : Marks := [
    ([(4, (.cols .cell .cell))],
      [(2105883, 2093432071, 31), (2440486, 2093853695, 26), (2630150, 2094092759, 23), (2871199, 2094396664, 20), (3622503, 2095344387, 8),
      (4101596, 2095949120, 1)])]

def p243_1h : List Nat := []

theorem p243_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 584, byPair 0 30 0⟩ 5 180 21 16 16 [(0, 16), (0, 15)] p243_1h p243_1 1 2 = true := by decide +kernel
theorem p243_1_runs : codes false 180 0 p243_1 = true := by decide +kernel
theorem p243_1_hard : hardAll 0 false 180 0 (p243_1h.filter fun y => Nat.blt ((180+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 243, part 2. -/
def p243_2 : Marks := [
    ([],
      [(4517788, 2096474691, 27), (4633373, 2096620690, 25), (4635759, 2096623704, 25), (5307416, 2097312204, 15), (5529834, 2097452786, 11),
      (5636160, 2097519999, 9)])]

def p243_2h : List Nat := []

theorem p243_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 584, byPair 0 30 0⟩ 5 180 21 16 16 [(0, 16), (0, 15)] p243_2h p243_2 2 3 = true := by decide +kernel
theorem p243_2_runs : codes false 180 0 p243_2 = true := by decide +kernel
theorem p243_2_hard : hardAll 0 false 180 0 (p243_2h.filter fun y => Nat.blt ((180+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 243, part 3. -/
def p243_3 : Marks := [
    ([],
      [(6869820, 2098300306, 23), (7592362, 2098757690, 12), (8170270, 2099123702, 3)])]

def p243_3h : List Nat := []

theorem p243_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 584, byPair 0 30 0⟩ 5 180 21 16 16 [(0, 16), (0, 15)] p243_3h p243_3 3 4 = true := by decide +kernel
theorem p243_3_runs : codes false 180 0 p243_3 = true := by decide +kernel
theorem p243_3_hard : hardAll 0 false 180 0 (p243_3h.filter fun y => Nat.blt ((180+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

end AsIf.Lgamma
