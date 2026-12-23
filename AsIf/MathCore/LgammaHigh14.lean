import AsIf.MathCore.LgammaSweep
import AsIf.MathCore.LgammaEnd

/-! Sweeps of `lgammaf`: inputs from `2^70` on. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 238, part 0. -/
def p238_0 : Marks := [
    ([],
      [(1239867, 2049877171, 13), (1412821, 2050085489, 10), (1448743, 2050128762, 9), (1607514, 2050320048, 7)])]

def p238_0h : List Nat := []

theorem p238_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 579, byPair 0 30 0⟩ 5 175 21 16 16 [(0, 16)] p238_0h p238_0 0 1 = true := by decide +kernel
theorem p238_0_runs : codes false 175 0 p238_0 = true := by decide +kernel
theorem p238_0_hard : hardAll 0 false 175 0 (p238_0h.filter fun y => Nat.blt ((175+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 238, part 1. -/
def p238_1 : Marks := [
    ([],
      [(3034303, 2052040729, 17), (3298242, 2052359351, 13), (3341938, 2052412110, 13), (3376242, 2052453529, 12), (3473998, 2052571573, 10),
      (3579083, 2052698479, 9), (3800550, 2052965984, 6)])]

def p238_1h : List Nat := []

theorem p238_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 579, byPair 0 30 0⟩ 5 175 21 16 16 [(0, 16)] p238_1h p238_1 1 2 = true := by decide +kernel
theorem p238_1_runs : codes false 175 0 p238_1 = true := by decide +kernel
theorem p238_1_hard : hardAll 0 false 175 0 (p238_1h.filter fun y => Nat.blt ((175+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 238, part 2. -/
def p238_2 : Marks := [
    ([],
      [(4242235, 2053499670, 31), (5204213, 2054662847, 16), (5223309, 2054685949, 16), (5470691, 2054985251, 12), (5726682, 2055252001, 8)])]

def p238_2h : List Nat := []

theorem p238_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 579, byPair 0 30 0⟩ 5 175 21 16 16 [(0, 16)] p238_2h p238_2 2 3 = true := by decide +kernel
theorem p238_2_runs : codes false 175 0 p238_2 = true := by decide +kernel
theorem p238_2_hard : hardAll 0 false 175 0 (p238_2h.filter fun y => Nat.blt ((175+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 238, part 3. -/
def p238_3 : Marks := [
    ([],
      [(6670623, 2055823472, 26), (7464754, 2056304607, 14)])]

def p238_3h : List Nat := []

theorem p238_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 579, byPair 0 30 0⟩ 5 175 21 16 16 [(0, 16)] p238_3h p238_3 3 4 = true := by decide +kernel
theorem p238_3_runs : codes false 175 0 p238_3 = true := by decide +kernel
theorem p238_3_hard : hardAll 0 false 175 0 (p238_3h.filter fun y => Nat.blt ((175+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 239, part 0. -/
def p239_0 : Marks := [
    ([],
      [(1154306, 2058266094, 14), (1231099, 2058359405, 13), (1619151, 2058831066, 7), (2024954, 2059324554, 1)])]

def p239_0h : List Nat := []

theorem p239_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 580, byPair 0 30 0⟩ 5 176 21 16 16 [(0, 16)] p239_0h p239_0 0 1 = true := by decide +kernel
theorem p239_0_runs : codes false 176 0 p239_0 = true := by decide +kernel
theorem p239_0_hard : hardAll 0 false 176 0 (p239_0h.filter fun y => Nat.blt ((176+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 239, part 1. -/
def p239_1 : Marks := [
    ([],
      [(2420027, 2059805230, 27), (2528497, 2059937244, 25), (2688377, 2060131856, 22), (2852600, 2060331792, 20), (3196869, 2060751048, 15),
      (3297717, 2060873894, 13), (3509581, 2061132013, 10), (3726515, 2061396372, 7), (3817416, 2061507162, 5)])]

def p239_1h : List Nat := [2905716]

theorem p239_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 580, byPair 0 30 0⟩ 5 176 21 16 16 [(0, 16)] p239_1h p239_1 1 2 = true := by decide +kernel
theorem p239_1_runs : codes false 176 0 p239_1 = true := by decide +kernel
theorem p239_1_hard : hardAll 0 false 176 0 (p239_1h.filter fun y => Nat.blt ((176+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 239, part 2. -/
def p239_2 : Marks := [
    ([],
      [(4205630, 2061980440, 31), (4284534, 2062076656, 30), (4487445, 2062324121, 27), (4537169, 2062384771, 26), (5280684, 2063292012, 15),
      (5400278, 2063438000, 13), (6122522, 2063958777, 2), (6147244, 2063973878, 2)])]

def p239_2h : List Nat := []

theorem p239_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 580, byPair 0 30 0⟩ 5 176 21 16 16 [(0, 16)] p239_2h p239_2 2 3 = true := by decide +kernel
theorem p239_2_runs : codes false 176 0 p239_2 = true := by decide +kernel
theorem p239_2_hard : hardAll 0 false 176 0 (p239_2h.filter fun y => Nat.blt ((176+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 239, part 3. -/
def p239_3 : Marks := [
    ([],
      [(6563579, 2064228220, 27), (6720467, 2064324089, 25), (6891541, 2064428640, 22), (7991471, 2065101207, 6)])]

def p239_3h : List Nat := []

theorem p239_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 580, byPair 0 30 0⟩ 5 176 21 16 16 [(0, 16)] p239_3h p239_3 3 4 = true := by decide +kernel
theorem p239_3_runs : codes false 176 0 p239_3 = true := by decide +kernel
theorem p239_3_hard : hardAll 0 false 176 0 (p239_3h.filter fun y => Nat.blt ((176+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 240, part 0. -/
def p240_0 : Marks := [
    ([],
      [(108134, 2065476534, 30), (137853, 2065512913, 29), (304506, 2065716937, 27), (550688, 2066018414, 23), (625349, 2066109866, 22),
      (832283, 2066363389, 19), (1402796, 2067062719, 10), (1835014, 2067592875, 3), (1952172, 2067736629, 2)])]

def p240_0h : List Nat := []

theorem p240_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 581, byPair 0 30 0⟩ 5 177 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12)] p240_0h p240_0 0 1 = true := by decide +kernel
theorem p240_0_runs : codes false 177 0 p240_0 = true := by decide +kernel
theorem p240_0_hard : hardAll 0 false 177 0 (p240_0h.filter fun y => Nat.blt ((177+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 240, part 1. -/
def p240_1 : Marks := [
    ([],
      [(2742288, 2068706647, 22), (2761997, 2068730855, 21), (2803545, 2068781889, 21), (2861719, 2068853348, 20), (2952805, 2068965247, 18),
      (3374345, 2069483251, 12)])]

def p240_1h : List Nat := []

theorem p240_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 581, byPair 0 30 0⟩ 5 177 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12)] p240_1h p240_1 1 2 = true := by decide +kernel
theorem p240_1_runs : codes false 177 0 p240_1 = true := by decide +kernel
theorem p240_1_hard : hardAll 0 false 177 0 (p240_1h.filter fun y => Nat.blt ((177+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 240, part 2. -/
def p240_2 : Marks := [
    ([(14, (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)))],
      [(4354380, 2070688453, 29), (5142586, 2071658612, 17), (5632764, 2072124243, 10), (5686491, 2072157335, 9), (5760071, 2072202660, 8),
      (6113629, 2072420486, 2)])]

def p240_2h : List Nat := []

theorem p240_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 581, byPair 0 30 0⟩ 5 177 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12)] p240_2h p240_2 2 3 = true := by decide +kernel
theorem p240_2_runs : codes false 177 0 p240_2 = true := by decide +kernel
theorem p240_2_hard : hardAll 0 false 177 0 (p240_2h.filter fun y => Nat.blt ((177+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 240, part 3. -/
def p240_3 : Marks := [
    ([],
      [(7269089, 2073132826, 17), (8367485, 2073810605, 0)])]

def p240_3h : List Nat := []

theorem p240_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 581, byPair 0 30 0⟩ 5 177 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12)] p240_3h p240_3 3 4 = true := by decide +kernel
theorem p240_3_runs : codes false 177 0 p240_3 = true := by decide +kernel
theorem p240_3_hard : hardAll 0 false 177 0 (p240_3h.filter fun y => Nat.blt ((177+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

end AsIf.Lgamma
