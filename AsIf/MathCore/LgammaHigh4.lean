import AsIf.MathCore.LgammaSweep
import AsIf.MathCore.LgammaEnd

/-! Sweeps of `lgammaf`: inputs from `2^70` on. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 206, part 0. -/
def p206_0 : Marks := [
    ([],
      [(132384, 1775926750, 29), (150322, 1775957456, 29), (209028, 1776057952, 28), (600968, 1776729220, 22), (687438, 1776877387, 21),
      (897353, 1777237188, 18), (969799, 1777361397, 17), (1022532, 1777451818, 16), (1147367, 1777665912, 14), (1178466, 1777719254, 14),
      (1467639, 1778215413, 9), (1636745, 1778445291, 7)])]

def p206_0h : List Nat := []

theorem p206_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 546, byPair 0 30 0⟩ 5 143 21 16 16 [(0, 16)] p206_0h p206_0 0 1 = true := by decide +kernel
theorem p206_0_runs : codes false 143 0 p206_0 = true := by decide +kernel
theorem p206_0_hard : hardAll 0 false 143 0 (p206_0h.filter fun y => Nat.blt ((143+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 206, part 1. -/
def p206_1 : Marks := [
    ([],
      [(3071629, 1779678512, 17), (3449106, 1780003419, 11), (4059557, 1780529250, 2)])]

def p206_1h : List Nat := []

theorem p206_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 546, byPair 0 30 0⟩ 5 143 21 16 16 [(0, 16)] p206_1h p206_1 1 2 = true := by decide +kernel
theorem p206_1_runs : codes false 143 0 p206_1 = true := by decide +kernel
theorem p206_1_hard : hardAll 0 false 143 0 (p206_1h.filter fun y => Nat.blt ((143+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 206, part 2. -/
def p206_2 : Marks := [
    ([],
      [(5259622, 1781564307, 15), (5276035, 1781578474, 15), (6279395, 1782445164, 0)])]

def p206_2h : List Nat := []

theorem p206_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 546, byPair 0 30 0⟩ 5 143 21 16 16 [(0, 16)] p206_2h p206_2 2 3 = true := by decide +kernel
theorem p206_2_runs : codes false 143 0 p206_2 = true := by decide +kernel
theorem p206_2_hard : hardAll 0 false 143 0 (p206_2h.filter fun y => Nat.blt ((143+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 206, part 3. -/
def p206_3 : Marks := [
    ([],
      [(6295089, 1782458729, 31), (7579237, 1783569537, 12), (7657554, 1783637336, 11), (7739992, 1783708710, 9), (7868280, 1783819792, 7),
      (7889168, 1783837879, 7)])]

def p206_3h : List Nat := []

theorem p206_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 546, byPair 0 30 0⟩ 5 143 21 16 16 [(0, 16)] p206_3h p206_3 3 4 = true := by decide +kernel
theorem p206_3_runs : codes false 143 0 p206_3 = true := by decide +kernel
theorem p206_3_hard : hardAll 0 false 143 0 (p206_3h.filter fun y => Nat.blt ((143+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 207, part 0. -/
def p207_0 : Marks := [
    ([],
      [(109574, 1784460393, 30), (309960, 1784807790, 27), (376558, 1784923279, 26), (833258, 1785715673, 19), (1098832, 1786176782, 15),
      (1282607, 1786496001, 12), (1320509, 1786561852, 11), (1357095, 1786625420, 11), (1418319, 1786731806, 10)])]

def p207_0h : List Nat := []

theorem p207_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 547, byPair 0 30 0⟩ 5 144 21 16 16 [(0, 16)] p207_0h p207_0 0 1 = true := by decide +kernel
theorem p207_0_runs : codes false 144 0 p207_0 = true := by decide +kernel
theorem p207_0_hard : hardAll 0 false 144 0 (p207_0h.filter fun y => Nat.blt ((144+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 207, part 1. -/
def p207_1 : Marks := [
    ([],
      [(2875815, 1788020651, 20), (3083062, 1788201200, 16), (3375143, 1788455756, 12), (3694361, 1788734091, 7), (3769477, 1788799605, 6),
      (3975799, 1788979594, 3)])]

def p207_1h : List Nat := []

theorem p207_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 547, byPair 0 30 0⟩ 5 144 21 16 16 [(0, 16)] p207_1h p207_1 1 2 = true := by decide +kernel
theorem p207_1_runs : codes false 144 0 p207_1 = true := by decide +kernel
theorem p207_1_hard : hardAll 0 false 144 0 (p207_1h.filter fun y => Nat.blt ((144+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 207, part 2. -/
def p207_2 : Marks := [
    ([],
      [(5093475, 1789955528, 18), (5629027, 1790423683, 10), (5647070, 1790439461, 9), (5842086, 1790610019, 6), (5843307, 1790611086, 6),
      (6252344, 1790968959, 0)])]

def p207_2h : List Nat := []

theorem p207_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 547, byPair 0 30 0⟩ 5 144 21 16 16 [(0, 16)] p207_2h p207_2 2 3 = true := by decide +kernel
theorem p207_2_runs : codes false 144 0 p207_2 = true := by decide +kernel
theorem p207_2_hard : hardAll 0 false 144 0 (p207_2h.filter fun y => Nat.blt ((144+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 207, part 3. -/
def p207_3 : Marks := [
    ([],
      [(6465698, 1791155698, 29), (6866385, 1791506527, 23), (8152978, 1792634122, 3)])]

def p207_3h : List Nat := []

theorem p207_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 547, byPair 0 30 0⟩ 5 144 21 16 16 [(0, 16)] p207_3h p207_3 3 4 = true := by decide +kernel
theorem p207_3_runs : codes false 144 0 p207_3 = true := by decide +kernel
theorem p207_3_hard : hardAll 0 false 144 0 (p207_3h.filter fun y => Nat.blt ((144+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 208, part 0. -/
def p208_0 : Marks := [
    ([(11, (.cols .cell .cell)), (12, (.cols .cell (.cols .cell .cell)))],
      [(369180, 1793488793, 26), (1087253, 1794750535, 15), (1114780, 1794798938, 14), (1172160, 1794899843, 14), (1569294, 1795380307, 8),
      (1807317, 1795589798, 4)])]

def p208_0h : List Nat := []

theorem p208_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 548, byPair 0 30 0⟩ 5 145 21 16 16 [(0, 16), (0, 15), (0, 14)] p208_0h p208_0 0 1 = true := by decide +kernel
theorem p208_0_runs : codes false 145 0 p208_0 = true := by decide +kernel
theorem p208_0_hard : hardAll 0 false 145 0 (p208_0h.filter fun y => Nat.blt ((145+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 208, part 1. -/
def p208_1 : Marks := [
    ([],
      [(2241873, 1795972486, 29), (3696785, 1797255703, 7), (3729355, 1797284462, 7)])]

def p208_1h : List Nat := []

theorem p208_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 548, byPair 0 30 0⟩ 5 145 21 16 16 [(0, 16), (0, 15), (0, 14)] p208_1h p208_1 1 2 = true := by decide +kernel
theorem p208_1_runs : codes false 145 0 p208_1 = true := by decide +kernel
theorem p208_1_hard : hardAll 0 false 145 0 (p208_1h.filter fun y => Nat.blt ((145+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 208, part 2. -/
def p208_2 : Marks := [
    ([],
      [(4261819, 1797754813, 30), (4516579, 1797979981, 27), (4658626, 1798105562, 24), (5383186, 1798746502, 13), (5491114, 1798842025, 12)])]

def p208_2h : List Nat := [4814716]

theorem p208_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 548, byPair 0 30 0⟩ 5 145 21 16 16 [(0, 16), (0, 15), (0, 14)] p208_2h p208_2 2 3 = true := by decide +kernel
theorem p208_2_runs : codes false 145 0 p208_2 = true := by decide +kernel
theorem p208_2_hard : hardAll 0 false 145 0 (p208_2h.filter fun y => Nat.blt ((145+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 208, part 3. -/
def p208_3 : Marks := [
    ([],
      [(6685321, 1799899838, 25), (6687980, 1799902195, 25), (7039046, 1800213452, 20), (8282808, 1801317163, 1), (8368675, 1801393417, 0)])]

def p208_3h : List Nat := []

theorem p208_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 548, byPair 0 30 0⟩ 5 145 21 16 16 [(0, 16), (0, 15), (0, 14)] p208_3h p208_3 3 4 = true := by decide +kernel
theorem p208_3_runs : codes false 145 0 p208_3 = true := by decide +kernel
theorem p208_3_hard : hardAll 0 false 145 0 (p208_3h.filter fun y => Nat.blt ((145+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

end AsIf.Lgamma
