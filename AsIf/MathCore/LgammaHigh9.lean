import AsIf.MathCore.LgammaSweep
import AsIf.MathCore.LgammaEnd

/-! Sweeps of `lgammaf`: inputs from `2^70` on. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 222, part 0. -/
def p222_0 : Marks := [
    ([],
      [(409413, 1913135296, 25), (737227, 1913472919, 20), (785429, 1913522580, 20), (1116630, 1913863905, 14), (1156176, 1913904671, 14),
      (1208098, 1913958201, 13), (1218259, 1913968677, 13), (1446513, 1914204050, 9), (1725036, 1914491373, 5), (1881272, 1914652598, 3)])]

def p222_0h : List Nat := []

theorem p222_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 563, byPair 0 30 0⟩ 5 159 21 16 16 [(0, 16)] p222_0h p222_0 0 1 = true := by decide +kernel
theorem p222_0_runs : codes false 159 0 p222_0 = true := by decide +kernel
theorem p222_0_hard : hardAll 0 false 159 0 (p222_0h.filter fun y => Nat.blt ((159+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 222, part 1. -/
def p222_1 : Marks := [
    ([],
      [(2349625, 1915136127, 28), (2436910, 1915226276, 26), (2548727, 1915341778, 25), (2594390, 1915388951, 24), (2659554, 1915456276, 23),
      (3619694, 1916448919, 8), (4063504, 1916908166, 1), (4167667, 1917015988, 0)])]

def p222_1h : List Nat := []

theorem p222_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 563, byPair 0 30 0⟩ 5 159 21 16 16 [(0, 16)] p222_1h p222_1 1 2 = true := by decide +kernel
theorem p222_1_runs : codes false 159 0 p222_1 = true := by decide +kernel
theorem p222_1_hard : hardAll 0 false 159 0 (p222_1h.filter fun y => Nat.blt ((159+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 222, part 2. -/
def p222_2 : Marks := [
    ([],
      [(4420546, 1917277806, 28), (4775848, 1917645799, 23), (5200463, 1918085777, 16), (5340706, 1918231140, 14), (5969821, 1918883494, 4),
      (6033348, 1918949392, 3), (6118421, 1919037648, 2), (6263171, 1919187830, 0)])]

def p222_2h : List Nat := []

theorem p222_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 563, byPair 0 30 0⟩ 5 159 21 16 16 [(0, 16)] p222_2h p222_2 2 3 = true := by decide +kernel
theorem p222_2_runs : codes false 159 0 p222_2 = true := by decide +kernel
theorem p222_2_hard : hardAll 0 false 159 0 (p222_2h.filter fun y => Nat.blt ((159+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 222, part 3. -/
def p222_3 : Marks := [
    ([],
      [(6589982, 1919526986, 27), (6612558, 1919550420, 27), (6703721, 1919645049, 25), (7247491, 1920209670, 17), (7648559, 1920626306, 11),
      (7879112, 1920865880, 7)])]

def p222_3h : List Nat := []

theorem p222_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 563, byPair 0 30 0⟩ 5 159 21 16 16 [(0, 16)] p222_3h p222_3 3 4 = true := by decide +kernel
theorem p222_3_runs : codes false 159 0 p222_3 = true := by decide +kernel
theorem p222_3_hard : hardAll 0 false 159 0 (p222_3h.filter fun y => Nat.blt ((159+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 223, part 0. -/
def p223_0 : Marks := [
    ([],
      [])]

def p223_0h : List Nat := []

theorem p223_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 564, byPair 0 30 0⟩ 5 160 21 16 16 [(0, 16)] p223_0h p223_0 0 1 = true := by decide +kernel
theorem p223_0_runs : codes false 160 0 p223_0 = true := by decide +kernel
theorem p223_0_hard : hardAll 0 false 160 0 (p223_0h.filter fun y => Nat.blt ((160+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 223, part 1. -/
def p223_1 : Marks := [
    ([],
      [(2110762, 1923391805, 31), (2984847, 1924304227, 18), (3297000, 1924630331, 13), (3327120, 1924661804, 13), (3502875, 1924845478, 10),
      (3758610, 1925112807, 6), (3893327, 1925253666, 4), (4082921, 1925451944, 1), (4128714, 1925499841, 1)])]

def p223_1h : List Nat := []

theorem p223_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 564, byPair 0 30 0⟩ 5 160 21 16 16 [(0, 16)] p223_1h p223_1 1 2 = true := by decide +kernel
theorem p223_1_runs : codes false 160 0 p223_1 = true := by decide +kernel
theorem p223_1_hard : hardAll 0 false 160 0 (p223_1h.filter fun y => Nat.blt ((160+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 223, part 2. -/
def p223_2 : Marks := [
    ([],
      [(4309460, 1925688917, 30), (4451556, 1925837589, 28), (4510791, 1925899573, 27), (4603543, 1925996638, 25), (5233557, 1926656218, 16),
      (5567696, 1927006225, 11), (5618175, 1927059112, 10), (5622742, 1927063896, 10), (5755935, 1927203458, 8), (5935915, 1927392074, 5),
      (6273968, 1927746443, 0)])]

def p223_2h : List Nat := []

theorem p223_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 564, byPair 0 30 0⟩ 5 160 21 16 16 [(0, 16)] p223_2h p223_2 2 3 = true := by decide +kernel
theorem p223_2_runs : codes false 160 0 p223_2 = true := by decide +kernel
theorem p223_2_hard : hardAll 0 false 160 0 (p223_2h.filter fun y => Nat.blt ((160+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 223, part 3. -/
def p223_3 : Marks := [
    ([],
      [(6422119, 1927901783, 30), (6634314, 1928124314, 26), (6664780, 1928156269, 26), (6723527, 1928217887, 25), (6811205, 1928309858, 24),
      (6987808, 1928495132, 21), (7546698, 1929081671, 12), (7990303, 1929463640, 6)])]

def p223_3h : List Nat := []

theorem p223_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 564, byPair 0 30 0⟩ 5 160 21 16 16 [(0, 16)] p223_3h p223_3 3 4 = true := by decide +kernel
theorem p223_3_runs : codes false 160 0 p223_3 = true := by decide +kernel
theorem p223_3_hard : hardAll 0 false 160 0 (p223_3h.filter fun y => Nat.blt ((160+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 224, part 0. -/
def p224_0 : Marks := [
    ([],
      [(172593, 1929854168, 29), (435415, 1930130421, 25), (837446, 1930553235, 19), (1556105, 1931309718, 8), (1794513, 1931560855, 4),
      (2066919, 1931847914, 0)])]

def p224_0h : List Nat := []

theorem p224_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 565, byPair 0 30 0⟩ 5 161 21 16 16 [(0, 16)] p224_0h p224_0 0 1 = true := by decide +kernel
theorem p224_0_runs : codes false 161 0 p224_0 = true := by decide +kernel
theorem p224_0_hard : hardAll 0 false 161 0 (p224_0h.filter fun y => Nat.blt ((161+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 224, part 1. -/
def p224_1 : Marks := [
    ([],
      [(3395213, 1933249191, 12), (3458626, 1933316149, 11), (4191097, 1934089946, 0)])]

def p224_1h : List Nat := []

theorem p224_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 565, byPair 0 30 0⟩ 5 161 21 16 16 [(0, 16)] p224_1h p224_1 1 2 = true := by decide +kernel
theorem p224_1_runs : codes false 161 0 p224_1 = true := by decide +kernel
theorem p224_1_hard : hardAll 0 false 161 0 (p224_1h.filter fun y => Nat.blt ((161+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 224, part 2. -/
def p224_2 : Marks := [
    ([],
      [(4299789, 1934204827, 30), (5529742, 1935505811, 11), (5793129, 1935784635, 7), (5928723, 1935928207, 5), (6241046, 1936258980, 0)])]

def p224_2h : List Nat := []

theorem p224_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 565, byPair 0 30 0⟩ 5 161 21 16 16 [(0, 16)] p224_2h p224_2 2 3 = true := by decide +kernel
theorem p224_2_runs : codes false 161 0 p224_2 = true := by decide +kernel
theorem p224_2_hard : hardAll 0 false 161 0 (p224_2h.filter fun y => Nat.blt ((161+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 224, part 3. -/
def p224_3 : Marks := [
    ([],
      [(6624027, 1936664727, 26), (7286791, 1937367246, 16), (7437234, 1937526775, 14), (7501299, 1937594716, 13)])]

def p224_3h : List Nat := [7915405]

theorem p224_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 565, byPair 0 30 0⟩ 5 161 21 16 16 [(0, 16)] p224_3h p224_3 3 4 = true := by decide +kernel
theorem p224_3_runs : codes false 161 0 p224_3 = true := by decide +kernel
theorem p224_3_hard : hardAll 0 false 161 0 (p224_3h.filter fun y => Nat.blt ((161+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

end AsIf.Lgamma
