import AsIf.MathCore.LgammaSweep
import AsIf.MathCore.LgammaEnd

/-! Sweeps of `lgammaf`: inputs from `2^70` on. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 203, part 0. -/
def p203_0 : Marks := [
    ([(3, (.cols .cell .cell))],
      [(192839, 1750306770, 29), (210911, 1750336533, 28), (330778, 1750533981, 26), (929613, 1751521150, 17), (1064779, 1751744138, 15),
      (1266841, 1752077599, 12), (1435800, 1752356532, 10), (1831723, 1753010510, 4), (1950394, 1753206623, 2), (2054116, 1753298570, 0),
      (2081335, 1753321068, 0)])]

def p203_0h : List Nat := [1808771]

theorem p203_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 543, byPair 0 30 0⟩ 5 140 21 16 16 [(0, 16), (0, 15)] p203_0h p203_0 0 1 = true := by decide +kernel
theorem p203_0_runs : codes false 140 0 p203_0 = true := by decide +kernel
theorem p203_0_hard : hardAll 0 false 140 0 (p203_0h.filter fun y => Nat.blt ((140+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 203, part 1. -/
def p203_1 : Marks := [
    ([],
      [(2637402, 1753780926, 23), (2830137, 1753940418, 20), (3269474, 1754304169, 14), (3576835, 1754558806, 9), (3627639, 1754600906, 8),
      (3863532, 1754796433, 5)])]

def p203_1h : List Nat := []

theorem p203_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 543, byPair 0 30 0⟩ 5 140 21 16 16 [(0, 16), (0, 15)] p203_1h p203_1 1 2 = true := by decide +kernel
theorem p203_1_runs : codes false 140 0 p203_1 = true := by decide +kernel
theorem p203_1_hard : hardAll 0 false 140 0 (p203_1h.filter fun y => Nat.blt ((140+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 203, part 2. -/
def p203_2 : Marks := [
    ([],
      [(4267483, 1755131424, 30), (4335515, 1755187862, 29), (4721519, 1755508191, 23), (4953587, 1755700859, 20), (5102133, 1755824220, 18),
      (5704332, 1756324575, 8), (5860519, 1756454413, 6)])]

def p203_2h : List Nat := []

theorem p203_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 543, byPair 0 30 0⟩ 5 140 21 16 16 [(0, 16), (0, 15)] p203_2h p203_2 2 3 = true := by decide +kernel
theorem p203_2_runs : codes false 140 0 p203_2 = true := by decide +kernel
theorem p203_2_hard : hardAll 0 false 140 0 (p203_2h.filter fun y => Nat.blt ((140+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 203, part 3. -/
def p203_3 : Marks := [
    ([],
      [(6433046, 1756930584, 29), (7024610, 1757422951, 20), (7238223, 1757600832, 17), (7508649, 1757826089, 13), (7581529, 1757886807, 12),
      (7961917, 1758203806, 6), (8256536, 1758449425, 2)])]

def p203_3h : List Nat := [8167583]

theorem p203_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 543, byPair 0 30 0⟩ 5 140 21 16 16 [(0, 16), (0, 15)] p203_3h p203_3 3 4 = true := by decide +kernel
theorem p203_3_runs : codes false 140 0 p203_3 = true := by decide +kernel
theorem p203_3_hard : hardAll 0 false 140 0 (p203_3h.filter fun y => Nat.blt ((140+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 204, part 0. -/
def p204_0 : Marks := [
    ([(4, (.cols (.cols (.cols .cell .cell) .cell) .cell)), (6, (.cols .cell .cell))],
      [(47437, 1758638681, 31), (278655, 1759024465, 27), (291178, 1759045365, 27), (333940, 1759116736, 26), (358247, 1759157307, 26),
      (560605, 1759495154, 23), (675157, 1759686468, 21), (1112334, 1760417011, 15), (1187558, 1760542779, 13), (1570656, 1761183563, 8),
      (1721255, 1761435589, 5), (1738539, 1761464518, 5), (1760765, 1761501719, 5), (2046548, 1761793939, 0)])]

def p204_0h : List Nat := []

theorem p204_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 544, byPair 0 30 0⟩ 5 141 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p204_0h p204_0 0 1 = true := by decide +kernel
theorem p204_0_runs : codes false 141 0 p204_0 = true := by decide +kernel
theorem p204_0_hard : hardAll 0 false 141 0 (p204_0h.filter fun y => Nat.blt ((141+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 204, part 1. -/
def p204_1 : Marks := [
    ([],
      [(2659213, 1762307232, 23), (2805577, 1762429936, 21), (2910354, 1762517795, 19), (3052066, 1762636648, 17), (3440798, 1762962814, 11),
      (3604144, 1763099930, 9), (3630681, 1763122209, 8)])]

def p204_1h : List Nat := []

theorem p204_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 544, byPair 0 30 0⟩ 5 141 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p204_1h p204_1 1 2 = true := by decide +kernel
theorem p204_1_runs : codes false 141 0 p204_1 = true := by decide +kernel
theorem p204_1_hard : hardAll 0 false 141 0 (p204_1h.filter fun y => Nat.blt ((141+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 204, part 2. -/
def p204_2 : Marks := [
    ([],
      [(4379294, 1763751074, 29), (4391828, 1763761608, 28), (4408013, 1763775213, 28), (5373986, 1764587709, 13), (5685413, 1764849884, 9),
      (5824461, 1764966977, 7), (6178433, 1765265154, 1)])]

def p204_2h : List Nat := []

theorem p204_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 544, byPair 0 30 0⟩ 5 141 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p204_2h p204_2 2 3 = true := by decide +kernel
theorem p204_2_runs : codes false 141 0 p204_2 = true := by decide +kernel
theorem p204_2_hard : hardAll 0 false 141 0 (p204_2h.filter fun y => Nat.blt ((141+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 204, part 3. -/
def p204_3 : Marks := [
    ([],
      [(6539940, 1765569818, 28), (6773663, 1765766863, 24), (6846891, 1765828610, 23), (7148508, 1766083001, 18), (7386545, 1766283830, 15),
      (7419041, 1766311251, 14), (7957767, 1766765994, 6), (8386506, 1767128094, 0)])]

def p204_3h : List Nat := [6693223]

theorem p204_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 544, byPair 0 30 0⟩ 5 141 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p204_3h p204_3 3 4 = true := by decide +kernel
theorem p204_3_runs : codes false 141 0 p204_3 = true := by decide +kernel
theorem p204_3_hard : hardAll 0 false 141 0 (p204_3h.filter fun y => Nat.blt ((141+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 205, part 0. -/
def p205_0 : Marks := [
    ([(6, (.cols (.cols (.cols .cell .cell) .cell) .cell)), (7, (.cols .cell .cell))],
      [(577296, 1768105845, 23), (596648, 1768138581, 22), (924509, 1768693407, 17), (994112, 1768811239, 16), (1038354, 1768886146, 16),
      (1507155, 1769680276, 9), (1591718, 1769823597, 7), (2071319, 1770316576, 0)])]

def p205_0h : List Nat := []

theorem p205_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 545, byPair 0 30 0⟩ 5 142 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p205_0h p205_0 0 1 = true := by decide +kernel
theorem p205_0_runs : codes false 142 0 p205_0 = true := by decide +kernel
theorem p205_0_hard : hardAll 0 false 142 0 (p205_0h.filter fun y => Nat.blt ((142+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 205, part 1. -/
def p205_1 : Marks := [
    ([],
      [(2350242, 1770553221, 28), (2445709, 1770634244, 26), (2690913, 1770842409, 22), (3238602, 1771307671, 14), (3353658, 1771405463, 12),
      (4041868, 1771990771, 2)])]

def p205_1h : List Nat := []

theorem p205_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 545, byPair 0 30 0⟩ 5 142 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p205_1h p205_1 1 2 = true := by decide +kernel
theorem p205_1_runs : codes false 142 0 p205_1 = true := by decide +kernel
theorem p205_1_hard : hardAll 0 false 142 0 (p205_1h.filter fun y => Nat.blt ((142+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 205, part 2. -/
def p205_2 : Marks := [
    ([],
      [(4904685, 1772725415, 21), (5272418, 1773038789, 15), (5307272, 1773068499, 15), (5700526, 1773403810, 9)])]

def p205_2h : List Nat := []

theorem p205_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 545, byPair 0 30 0⟩ 5 142 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p205_2h p205_2 2 3 = true := by decide +kernel
theorem p205_2_runs : codes false 142 0 p205_2 = true := by decide +kernel
theorem p205_2_hard : hardAll 0 false 142 0 (p205_2h.filter fun y => Nat.blt ((142+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 205, part 3. -/
def p205_3 : Marks := [
    ([],
      [(6340006, 1773949430, 31), (6866775, 1774399208, 23), (7117649, 1774613516, 19), (7579991, 1775008635, 12), (7729141, 1775136145, 10)])]

def p205_3h : List Nat := []

theorem p205_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 545, byPair 0 30 0⟩ 5 142 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p205_3h p205_3 3 4 = true := by decide +kernel
theorem p205_3_runs : codes false 142 0 p205_3 = true := by decide +kernel
theorem p205_3_hard : hardAll 0 false 142 0 (p205_3h.filter fun y => Nat.blt ((142+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

end AsIf.Lgamma
