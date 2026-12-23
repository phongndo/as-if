import AsIf.MathCore.LgammaSweep
import AsIf.MathCore.LgammaEnd

/-! Sweeps of `lgammaf`: inputs from `2^70` on. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 225, part 0. -/
def p225_0 : Marks := [
    ([],
      [(1064027, 1939282633, 15), (1314921, 1939549447, 11), (1329151, 1939564584, 11), (1421663, 1939662993, 10), (1519370, 1939766945, 8),
      (1549492, 1939798995, 8), (1587082, 1939838993, 7), (1772686, 1940036519, 4), (1914934, 1940187940, 2), (2019552, 1940299323, 1)])]

def p225_0h : List Nat := []

theorem p225_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 566, byPair 0 30 0⟩ 5 162 21 16 16 [(0, 16)] p225_0h p225_0 0 1 = true := by decide +kernel
theorem p225_0_runs : codes false 162 0 p225_0 = true := by decide +kernel
theorem p225_0_hard : hardAll 0 false 162 0 (p225_0h.filter fun y => Nat.blt ((162+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 225, part 1. -/
def p225_1 : Marks := [
    ([],
      [(2993318, 1941336834, 18), (2994739, 1941338348, 18), (3567881, 1941949626, 9), (3749854, 1942143799, 6), (3929844, 1942335896, 4)])]

def p225_1h : List Nat := []

theorem p225_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 566, byPair 0 30 0⟩ 5 162 21 16 16 [(0, 16)] p225_1h p225_1 1 2 = true := by decide +kernel
theorem p225_1_runs : codes false 162 0 p225_1 = true := by decide +kernel
theorem p225_1_hard : hardAll 0 false 162 0 (p225_1h.filter fun y => Nat.blt ((162+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 225, part 2. -/
def p225_2 : Marks := [
    ([],
      [(4332327, 1942765603, 29), (4534647, 1942981683, 26), (4569450, 1943018857, 26), (4713248, 1943172472, 24), (5017530, 1943497606, 19),
      (5475591, 1943987260, 12), (5859383, 1944397704, 6)])]

def p225_2h : List Nat := []

theorem p225_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 566, byPair 0 30 0⟩ 5 162 21 16 16 [(0, 16)] p225_2h p225_2 2 3 = true := by decide +kernel
theorem p225_2_runs : codes false 162 0 p225_2 = true := by decide +kernel
theorem p225_2_hard : hardAll 0 false 162 0 (p225_2h.filter fun y => Nat.blt ((162+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 225, part 3. -/
def p225_3 : Marks := [
    ([],
      [(6337984, 1944909768, 31), (6438058, 1945016870, 29), (6778087, 1945380858, 24), (6984883, 1945602282, 21), (7226538, 1945861087, 17),
      (7723248, 1946275144, 10)])]

def p225_3h : List Nat := []

theorem p225_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 566, byPair 0 30 0⟩ 5 162 21 16 16 [(0, 16)] p225_3h p225_3 3 4 = true := by decide +kernel
theorem p225_3_runs : codes false 162 0 p225_3 = true := by decide +kernel
theorem p225_3_hard : hardAll 0 false 162 0 (p225_3h.filter fun y => Nat.blt ((162+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 226, part 0. -/
def p226_0 : Marks := [
    ([],
      [(758293, 1947445314, 20), (890533, 1947587297, 18), (1785434, 1948548885, 4), (2033392, 1948815543, 0)])]

def p226_0h : List Nat := []

theorem p226_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 567, byPair 0 30 0⟩ 5 163 21 16 16 [(0, 16), (0, 15)] p226_0h p226_0 0 1 = true := by decide +kernel
theorem p226_0_runs : codes false 163 0 p226_0 = true := by decide +kernel
theorem p226_0_hard : hardAll 0 false 163 0 (p226_0h.filter fun y => Nat.blt ((163+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 226, part 1. -/
def p226_1 : Marks := [
    ([],
      [(2102614, 1948890001, 31), (2646089, 1949474838, 23), (2916634, 1949766129, 19), (2970644, 1949824293, 18), (3185196, 1950055387, 15),
      (3409316, 1950296852, 11), (3653327, 1950559823, 8), (3787853, 1950704834, 6), (4047687, 1950984988, 2)])]

def p226_1h : List Nat := []

theorem p226_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 567, byPair 0 30 0⟩ 5 163 21 16 16 [(0, 16), (0, 15)] p226_1h p226_1 1 2 = true := by decide +kernel
theorem p226_1_runs : codes false 163 0 p226_1 = true := by decide +kernel
theorem p226_1_hard : hardAll 0 false 163 0 (p226_1h.filter fun y => Nat.blt ((163+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 226, part 2. -/
def p226_2 : Marks := [
    ([],
      [(4374589, 1951337574, 29), (5150493, 1952174957, 17), (5415398, 1952461013, 13), (5493198, 1952545039, 12), (5546286, 1952602380, 11),
      (5796692, 1952872890, 7), (5974367, 1953064870, 4)])]

def p226_2h : List Nat := []

theorem p226_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 567, byPair 0 30 0⟩ 5 163 21 16 16 [(0, 16), (0, 15)] p226_2h p226_2 2 3 = true := by decide +kernel
theorem p226_2_runs : codes false 163 0 p226_2 = true := by decide +kernel
theorem p226_2_hard : hardAll 0 false 163 0 (p226_2h.filter fun y => Nat.blt ((163+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 226, part 3. -/
def p226_3 : Marks := [
    ([(15, (.cols .cell .cell))],
      [(6424938, 1953551873, 29), (6523066, 1953657964, 28), (7272415, 1954468451, 17)])]

def p226_3h : List Nat := []

theorem p226_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 567, byPair 0 30 0⟩ 5 163 21 16 16 [(0, 16), (0, 15)] p226_3h p226_3 3 4 = true := by decide +kernel
theorem p226_3_runs : codes false 163 0 p226_3 = true := by decide +kernel
theorem p226_3_hard : hardAll 0 false 163 0 (p226_3h.filter fun y => Nat.blt ((163+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 227, part 0. -/
def p227_0 : Marks := [
    ([],
      [(50028, 1955165388, 31), (485217, 1955636929, 24), (1210529, 1956423561, 13), (1576458, 1956820756, 7), (1581450, 1956826175, 7),
      (1716540, 1956972863, 5)])]

def p227_0h : List Nat := []

theorem p227_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 568, byPair 0 30 0⟩ 5 164 21 16 16 [(0, 16)] p227_0h p227_0 0 1 = true := by decide +kernel
theorem p227_0_runs : codes false 164 0 p227_0 = true := by decide +kernel
theorem p227_0_hard : hardAll 0 false 164 0 (p227_0h.filter fun y => Nat.blt ((164+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 227, part 1. -/
def p227_1 : Marks := [
    ([],
      [(2277325, 1957582086, 29), (2457638, 1957778074, 26), (2493971, 1957817570, 25), (3511166, 1958924094, 10), (3865037, 1959309366, 5)])]

def p227_1h : List Nat := []

theorem p227_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 568, byPair 0 30 0⟩ 5 164 21 16 16 [(0, 16)] p227_1h p227_1 1 2 = true := by decide +kernel
theorem p227_1_runs : codes false 164 0 p227_1 = true := by decide +kernel
theorem p227_1_hard : hardAll 0 false 164 0 (p227_1h.filter fun y => Nat.blt ((164+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 227, part 2. -/
def p227_2 : Marks := [
    ([],
      [(4236279, 1959713722, 31), (4438391, 1959933933, 28), (5527291, 1961121187, 11), (5551729, 1961147848, 11), (5840890, 1961463362, 6),
      (5926553, 1961556850, 5), (6179529, 1961832982, 1), (6246975, 1961906613, 0)])]

def p227_2h : List Nat := []

theorem p227_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 568, byPair 0 30 0⟩ 5 164 21 16 16 [(0, 16)] p227_2h p227_2 2 3 = true := by decide +kernel
theorem p227_2_runs : codes false 164 0 p227_2 = true := by decide +kernel
theorem p227_2_hard : hardAll 0 false 164 0 (p227_2h.filter fun y => Nat.blt ((164+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 227, part 3. -/
def p227_3 : Marks := [
    ([],
      [])]

def p227_3h : List Nat := []

theorem p227_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 568, byPair 0 30 0⟩ 5 164 21 16 16 [(0, 16)] p227_3h p227_3 3 4 = true := by decide +kernel
theorem p227_3_runs : codes false 164 0 p227_3 = true := by decide +kernel
theorem p227_3_hard : hardAll 0 false 164 0 (p227_3h.filter fun y => Nat.blt ((164+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

end AsIf.Lgamma
