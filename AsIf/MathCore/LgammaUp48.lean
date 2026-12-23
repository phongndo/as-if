import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf`: positive inputs. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 181, part 0. -/
def p181_0 : Marks := [
    ([],
      [(211084, 1561689357, 28), (239416, 1561722519, 28), (324474, 1561822099, 27), (362885, 1561867076, 26), (489536, 1562015413, 24),
      (590081, 1562133215, 22), (643146, 1562195402, 22), (841637, 1562428101, 19), (1045133, 1562666804, 16), (1175760, 1562820105, 14),
      (1258597, 1562917348, 12), (1277335, 1562939349, 12), (1541975, 1563250178, 8), (1624322, 1563346943, 7), (1811795, 1563567319, 4)])]

def p181_0h : List Nat := []

theorem p181_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 521, byPair 0 30 0⟩ 5 118 21 16 16 [(0, 16)] p181_0h p181_0 0 1 = true := by decide +kernel
theorem p181_0_runs : codes false 118 0 p181_0 = true := by decide +kernel
theorem p181_0_hard : hardAll 12 false 118 0 p181_0h = true := by decide +kernel

/-- The exponent field 181, part 1. -/
def p181_1 : Marks := [
    ([],
      [(2528008, 1564410209, 25), (2995492, 1564961175, 18), (3383133, 1565418496, 12), (3535641, 1565598528, 10), (3550135, 1565615640, 9),
      (3799590, 1565910257, 6), (3884541, 1566010623, 4), (4071693, 1566231803, 1)])]

def p181_1h : List Nat := []

theorem p181_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 521, byPair 0 30 0⟩ 5 118 21 16 16 [(0, 16)] p181_1h p181_1 1 2 = true := by decide +kernel
theorem p181_1_runs : codes false 118 0 p181_1 = true := by decide +kernel
theorem p181_1_hard : hardAll 12 false 118 0 p181_1h = true := by decide +kernel

/-- The exponent field 181, part 2. -/
def p181_2 : Marks := [
    ([],
      [(4941444, 1567260820, 20), (4953449, 1567275035, 20), (5404168, 1567809007, 13), (5926374, 1568428243, 5), (5949527, 1568455712, 5)])]

def p181_2h : List Nat := []

theorem p181_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 521, byPair 0 30 0⟩ 5 118 21 16 16 [(0, 16)] p181_2h p181_2 2 3 = true := by decide +kernel
theorem p181_2_runs : codes false 118 0 p181_2 = true := by decide +kernel
theorem p181_2_hard : hardAll 12 false 118 0 p181_2h = true := by decide +kernel

/-- The exponent field 181, part 3. -/
def p181_3 : Marks := [
    ([],
      [(6359739, 1568806140, 30)])]

def p181_3h : List Nat := []

theorem p181_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 521, byPair 0 30 0⟩ 5 118 21 16 16 [(0, 16)] p181_3h p181_3 3 4 = true := by decide +kernel
theorem p181_3_runs : codes false 118 0 p181_3 = true := by decide +kernel
theorem p181_3_hard : hardAll 12 false 118 0 p181_3h = true := by decide +kernel

/-- The exponent field 182, part 0. -/
def p182_0 : Marks := [
    ([(9, (.cols (.cols .cell .cell) .cell))],
      [(509628, 1570620303, 24), (645932, 1570782972, 22), (914594, 1571103787, 18), (1228701, 1571479177, 13), (1511768, 1571817746, 8),
      (1512862, 1571819056, 8), (1538980, 1571850308, 8), (1809514, 1572174145, 4)])]

def p182_0h : List Nat := []

theorem p182_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 522, byPair 0 30 0⟩ 5 119 21 16 16 [(0, 16), (0, 15), (0, 14)] p182_0h p182_0 0 1 = true := by decide +kernel
theorem p182_0_runs : codes false 119 0 p182_0 = true := by decide +kernel
theorem p182_0_hard : hardAll 12 false 119 0 p182_0h = true := by decide +kernel

/-- The exponent field 182, part 1. -/
def p182_1 : Marks := [
    ([],
      [(2591337, 1573111254, 24), (2935348, 1573524150, 19), (3009507, 1573613202, 18), (3262712, 1573917370, 14), (3356224, 1574029747, 12),
      (3756944, 1574511569, 6), (3875980, 1574654777, 4), (3986205, 1574787418, 3), (4018715, 1574826545, 2), (4063614, 1574880587, 1)])]

def p182_1h : List Nat := []

theorem p182_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 522, byPair 0 30 0⟩ 5 119 21 16 16 [(0, 16), (0, 15), (0, 14)] p182_1h p182_1 1 2 = true := by decide +kernel
theorem p182_1_runs : codes false 119 0 p182_1 = true := by decide +kernel
theorem p182_1_hard : hardAll 12 false 119 0 p182_1h = true := by decide +kernel

/-- The exponent field 182, part 2. -/
def p182_2 : Marks := [
    ([],
      [(4843020, 1575819498, 22), (4849810, 1575827684, 21), (5170356, 1576214255, 17), (5195368, 1576244430, 16), (5345391, 1576425444, 14),
      (5627554, 1576766035, 10), (6217643, 1577268595, 1)])]

def p182_2h : List Nat := []

theorem p182_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 522, byPair 0 30 0⟩ 5 119 21 16 16 [(0, 16), (0, 15), (0, 14)] p182_2h p182_2 2 3 = true := by decide +kernel
theorem p182_2_runs : codes false 119 0 p182_2 = true := by decide +kernel
theorem p182_2_hard : hardAll 12 false 119 0 p182_2h = true := by decide +kernel

/-- The exponent field 182, part 3. -/
def p182_3 : Marks := [
    ([(13, (.cols .cell .cell))],
      [(7094312, 1577798803, 19), (7892558, 1578282256, 7), (8041880, 1578372762, 5), (8042139, 1578372919, 5), (8169866, 1578450352, 3),
      (8247526, 1578497440, 2)])]

def p182_3h : List Nat := []

theorem p182_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 522, byPair 0 30 0⟩ 5 119 21 16 16 [(0, 16), (0, 15), (0, 14)] p182_3h p182_3 3 4 = true := by decide +kernel
theorem p182_3_runs : codes false 119 0 p182_3 = true := by decide +kernel
theorem p182_3_hard : hardAll 12 false 119 0 p182_3h = true := by decide +kernel

/-- The exponent field 183, part 0. -/
def p183_0 : Marks := [
    ([(8, (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell) .cell))],
      [(1378, 1578584669, 31), (317146, 1578967883, 27), (427584, 1579101994, 25), (845818, 1579610270, 19), (928682, 1579711046, 17),
      (1103435, 1579923647, 15), (1273269, 1580130359, 12), (1353144, 1580227611, 11), (1404195, 1580289780, 10), (1447070, 1580341997, 9),
      (1585219, 1580510290, 7), (1586066, 1580511323, 7), (1588552, 1580514351, 7), (1899225, 1580893033, 3)])]

def p183_0h : List Nat := []

theorem p183_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 523, byPair 0 30 0⟩ 5 120 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12), (0, 11)] p183_0h p183_0 0 1 = true := by decide +kernel
theorem p183_0_runs : codes false 120 0 p183_0 = true := by decide +kernel
theorem p183_0_hard : hardAll 12 false 120 0 p183_0h = true := by decide +kernel

/-- The exponent field 183, part 1. -/
def p183_1 : Marks := [
    ([],
      [(2288407, 1581367823, 29), (2618611, 1581771011, 24), (3183626, 1582461621, 15), (3368083, 1582687268, 12), (3560130, 1582922298, 9),
      (3634305, 1583013100, 8), (3635888, 1583015037, 8), (3752264, 1583157530, 6), (3792155, 1583206380, 6), (3840107, 1583265109, 5),
      (4163027, 1583660749, 0)])]

def p183_1h : List Nat := [2410442]

theorem p183_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 523, byPair 0 30 0⟩ 5 120 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12), (0, 11)] p183_1h p183_1 1 2 = true := by decide +kernel
theorem p183_1_runs : codes false 120 0 p183_1 = true := by decide +kernel
theorem p183_1_hard : hardAll 12 false 120 0 p183_1h = true := by decide +kernel

/-- The exponent field 183, part 2. -/
def p183_2 : Marks := [
    ([(10, (.cols (.cols .cell .cell) .cell))],
      [(4610608, 1584209550, 25), (4879232, 1584539157, 21), (5110268, 1584822777, 18), (5298421, 1585053847, 15), (5452267, 1585242844, 12),
      (5488647, 1585287543, 12), (5536577, 1585346440, 11), (5917598, 1585630864, 5), (6104746, 1585745950, 2)])]

def p183_2h : List Nat := []

theorem p183_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 523, byPair 0 30 0⟩ 5 120 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12), (0, 11)] p183_2h p183_2 2 3 = true := by decide +kernel
theorem p183_2_runs : codes false 120 0 p183_2 = true := by decide +kernel
theorem p183_2_hard : hardAll 12 false 120 0 p183_2h = true := by decide +kernel

/-- The exponent field 183, part 3. -/
def p183_3 : Marks := [
    ([],
      [(6796101, 1586171421, 24), (7027704, 1586314063, 20), (7333279, 1586502348, 16), (7638637, 1586690593, 11), (8213103, 1587044978, 2)])]

def p183_3h : List Nat := []

theorem p183_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 523, byPair 0 30 0⟩ 5 120 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12), (0, 11)] p183_3h p183_3 3 4 = true := by decide +kernel
theorem p183_3_runs : codes false 120 0 p183_3 = true := by decide +kernel
theorem p183_3_hard : hardAll 12 false 120 0 p183_3h = true := by decide +kernel

end AsIf.Lgamma
