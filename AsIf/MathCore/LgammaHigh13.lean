import AsIf.MathCore.LgammaSweep
import AsIf.MathCore.LgammaEnd

/-! Sweeps of `lgammaf`: inputs from `2^70` on. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 235, part 0. -/
def p235_0 : Marks := [
    ([],
      [(253927, 2023243958, 28), (419939, 2023438242, 25), (541664, 2023580729, 23), (1063785, 2024192191, 15), (1135657, 2024276396, 14),
      (1383790, 2024567176, 10), (1684974, 2024920258, 6)])]

def p235_0h : List Nat := []

theorem p235_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 576, byPair 0 30 0⟩ 5 172 21 16 16 [(0, 16), (0, 15)] p235_0h p235_0 0 1 = true := by decide +kernel
theorem p235_0_runs : codes false 172 0 p235_0 = true := by decide +kernel
theorem p235_0_hard : hardAll 0 false 172 0 (p235_0h.filter fun y => Nat.blt ((172+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 235, part 1. -/
def p235_1 : Marks := [
    ([],
      [(2870906, 2026311867, 20), (2941856, 2026395187, 19), (3064601, 2026539346, 17), (3465912, 2027010816, 11), (3565344, 2027127664, 9)])]

def p235_1h : List Nat := []

theorem p235_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 576, byPair 0 30 0⟩ 5 172 21 16 16 [(0, 16), (0, 15)] p235_1h p235_1 1 2 = true := by decide +kernel
theorem p235_1_runs : codes false 172 0 p235_1 = true := by decide +kernel
theorem p235_1_hard : hardAll 0 false 172 0 (p235_1h.filter fun y => Nat.blt ((172+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 235, part 2. -/
def p235_2 : Marks := [
    ([(3, (.cols .cell .cell))],
      [(4330407, 2028027155, 29), (4354470, 2028055458, 29), (4437275, 2028152859, 28), (4717071, 2028482036, 24), (4739146, 2028508012, 23),
      (4778918, 2028554812, 23), (5037902, 2028859606, 19), (5439540, 2029332440, 12), (5671848, 2029606012, 9)])]

def p235_2h : List Nat := []

theorem p235_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 576, byPair 0 30 0⟩ 5 172 21 16 16 [(0, 16), (0, 15)] p235_2h p235_2 2 3 = true := by decide +kernel
theorem p235_2_runs : codes false 172 0 p235_2 = true := by decide +kernel
theorem p235_2_hard : hardAll 0 false 172 0 (p235_2h.filter fun y => Nat.blt ((172+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 235, part 3. -/
def p235_3 : Marks := [
    ([],
      [(6343094, 2030219980, 31), (7409805, 2030848826, 14), (7864833, 2031117246, 7), (8357396, 2031407921, 0)])]

def p235_3h : List Nat := []

theorem p235_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 576, byPair 0 30 0⟩ 5 172 21 16 16 [(0, 16), (0, 15)] p235_3h p235_3 3 4 = true := by decide +kernel
theorem p235_3_runs : codes false 172 0 p235_3 = true := by decide +kernel
theorem p235_3_hard : hardAll 0 false 172 0 (p235_3h.filter fun y => Nat.blt ((172+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 236, part 0. -/
def p236_0 : Marks := [
    ([],
      [(459151, 2031968573, 24), (863783, 2032446727, 18), (1785565, 2033537011, 4)])]

def p236_0h : List Nat := []

theorem p236_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 577, byPair 0 30 0⟩ 5 173 21 16 16 [(0, 16)] p236_0h p236_0 0 1 = true := by decide +kernel
theorem p236_0_runs : codes false 173 0 p236_0 = true := by decide +kernel
theorem p236_0_hard : hardAll 0 false 173 0 (p236_0h.filter fun y => Nat.blt ((173+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 236, part 1. -/
def p236_1 : Marks := [
    ([],
      [(2763663, 2034695333, 21), (3089854, 2035081932, 16), (3205647, 2035219205, 15), (3342388, 2035381334, 12), (3699898, 2035805337, 7),
      (3701321, 2035807025, 7), (3788339, 2035910254, 6), (3798138, 2035921879, 6), (3929127, 2036077289, 4), (3989859, 2036149350, 3)])]

def p236_1h : List Nat := []

theorem p236_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 577, byPair 0 30 0⟩ 5 173 21 16 16 [(0, 16)] p236_1h p236_1 1 2 = true := by decide +kernel
theorem p236_1_runs : codes false 173 0 p236_1 = true := by decide +kernel
theorem p236_1_hard : hardAll 0 false 173 0 (p236_1h.filter fun y => Nat.blt ((173+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 236, part 2. -/
def p236_2 : Marks := [
    ([],
      [(4238050, 2036443891, 31), (4340206, 2036565147, 29), (4452365, 2036698291, 28), (5352712, 2037767638, 14), (5458550, 2037893404, 12),
      (5638408, 2038107155, 9)])]

def p236_2h : List Nat := []

theorem p236_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 577, byPair 0 30 0⟩ 5 173 21 16 16 [(0, 16)] p236_2h p236_2 2 3 = true := by decide +kernel
theorem p236_2_runs : codes false 173 0 p236_2 = true := by decide +kernel
theorem p236_2_hard : hardAll 0 false 173 0 (p236_2h.filter fun y => Nat.blt ((173+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 236, part 3. -/
def p236_3 : Marks := [
    ([],
      [(6746284, 2038928165, 25), (8083231, 2039723922, 4), (8121922, 2039746964, 4)])]

def p236_3h : List Nat := []

theorem p236_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 577, byPair 0 30 0⟩ 5 173 21 16 16 [(0, 16)] p236_3h p236_3 3 4 = true := by decide +kernel
theorem p236_3_runs : codes false 173 0 p236_3 = true := by decide +kernel
theorem p236_3_hard : hardAll 0 false 173 0 (p236_3h.filter fun y => Nat.blt ((173+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 237, part 0. -/
def p237_0 : Marks := [
    ([],
      [(88612, 2040011380, 30), (126629, 2040056679, 30), (216469, 2040163738, 28), (598427, 2040619064, 22), (638124, 2040666401, 22),
      (1101981, 2041219731, 15), (1216751, 2041356693, 13), (1516218, 2041714169, 8), (2065916, 2042370710, 0)])]

def p237_0h : List Nat := []

theorem p237_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 578, byPair 0 30 0⟩ 5 174 21 16 16 [(0, 16)] p237_0h p237_0 0 1 = true := by decide +kernel
theorem p237_0_runs : codes false 174 0 p237_0 = true := by decide +kernel
theorem p237_0_hard : hardAll 0 false 174 0 (p237_0h.filter fun y => Nat.blt ((174+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 237, part 1. -/
def p237_1 : Marks := [
    ([],
      [(2401707, 2042771992, 27), (2416531, 2042789711, 27), (3124823, 2043636690, 16), (3228014, 2043760144, 14), (3521993, 2044111928, 10),
      (3648530, 2044263380, 8), (3725809, 2044355886, 7), (3875749, 2044535393, 4), (3943171, 2044616118, 3), (4074870, 2044773821, 1)])]

def p237_1h : List Nat := [3773587]

theorem p237_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 578, byPair 0 30 0⟩ 5 174 21 16 16 [(0, 16)] p237_1h p237_1 1 2 = true := by decide +kernel
theorem p237_1_runs : codes false 174 0 p237_1 = true := by decide +kernel
theorem p237_1_hard : hardAll 0 false 174 0 (p237_1h.filter fun y => Nat.blt ((174+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 237, part 2. -/
def p237_2 : Marks := [
    ([],
      [(5326510, 2046273653, 14), (5490139, 2046469863, 12), (5874120, 2046875387, 6)])]

def p237_2h : List Nat := []

theorem p237_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 578, byPair 0 30 0⟩ 5 174 21 16 16 [(0, 16)] p237_2h p237_2 2 3 = true := by decide +kernel
theorem p237_2_runs : codes false 174 0 p237_2 = true := by decide +kernel
theorem p237_2_hard : hardAll 0 false 174 0 (p237_2h.filter fun y => Nat.blt ((174+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 237, part 3. -/
def p237_3 : Marks := [
    ([],
      [(6454644, 2047223688, 29), (6539109, 2047274380, 28), (7094255, 2047607645, 19), (7125374, 2047626331, 19), (7820906, 2048044102, 8),
      (8282687, 2048321600, 1)])]

def p237_3h : List Nat := []

theorem p237_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 578, byPair 0 30 0⟩ 5 174 21 16 16 [(0, 16)] p237_3h p237_3 3 4 = true := by decide +kernel
theorem p237_3_runs : codes false 174 0 p237_3 = true := by decide +kernel
theorem p237_3_hard : hardAll 0 false 174 0 (p237_3h.filter fun y => Nat.blt ((174+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

end AsIf.Lgamma
