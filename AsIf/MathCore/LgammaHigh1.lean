import AsIf.MathCore.LgammaSweep
import AsIf.MathCore.LgammaEnd

/-! Sweeps of `lgammaf`: inputs from `2^70` on. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 197, part 0. -/
def p197_0 : Marks := [
    ([(30, (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)))],
      [(166517, 1698819905, 29), (167554, 1698821477, 29), (170634, 1698826149, 29), (296356, 1699016885, 27), (557124, 1699412680, 23),
      (1090749, 1700223355, 15), (1165960, 1700337690, 14), (1355450, 1700625835, 11), (2003924, 1701612786, 1)])]

def p197_0h : List Nat := []

theorem p197_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 537, byPair 0 30 0⟩ 5 134 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12)] p197_0h p197_0 0 1 = true := by decide +kernel
theorem p197_0_runs : codes false 134 0 p197_0 = true := by decide +kernel
theorem p197_0_hard : hardAll 0 false 134 0 (p197_0h.filter fun y => Nat.blt ((134+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 197, part 1. -/
def p197_1 : Marks := [
    ([(20, (.cols .cell .cell))],
      [(2216124, 1701936023, 30), (2446454, 1702287029, 26), (2595368, 1702514044, 24), (2633690, 1702572474, 23), (2717110, 1702699683, 22),
      (2993383, 1703004269, 18), (3195899, 1703158795, 15), (3260042, 1703207751, 14), (3870952, 1703674280, 4), (3974040, 1703753052, 3)])]

def p197_1h : List Nat := []

theorem p197_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 537, byPair 0 30 0⟩ 5 134 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12)] p197_1h p197_1 1 2 = true := by decide +kernel
theorem p197_1_runs : codes false 134 0 p197_1 = true := by decide +kernel
theorem p197_1_hard : hardAll 0 false 134 0 (p197_1h.filter fun y => Nat.blt ((134+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 197, part 2. -/
def p197_2 : Marks := [
    ([],
      [(4234773, 1703952344, 31), (4976085, 1704519421, 20), (5684958, 1705062287, 9), (5686361, 1705063362, 9), (6226972, 1705477747, 0)])]

def p197_2h : List Nat := []

theorem p197_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 537, byPair 0 30 0⟩ 5 134 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12)] p197_2h p197_2 2 3 = true := by decide +kernel
theorem p197_2_runs : codes false 134 0 p197_2 = true := by decide +kernel
theorem p197_2_hard : hardAll 0 false 134 0 (p197_2h.filter fun y => Nat.blt ((134+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 197, part 3. -/
def p197_3 : Marks := [
    ([],
      [(6615548, 1705775789, 27), (6925059, 1706013300, 22), (7380557, 1706363015, 15), (7463198, 1706426486, 14), (7983017, 1706825876, 6)])]

def p197_3h : List Nat := []

theorem p197_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 537, byPair 0 30 0⟩ 5 134 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12)] p197_3h p197_3 3 4 = true := by decide +kernel
theorem p197_3_runs : codes false 134 0 p197_3 = true := by decide +kernel
theorem p197_3_hard : hardAll 0 false 134 0 (p197_3h.filter fun y => Nat.blt ((134+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 198, part 0. -/
def p198_0 : Marks := [
    ([],
      [(190513, 1707430743, 29), (440266, 1707815131, 25), (522934, 1707942413, 24), (582799, 1708034600, 23), (613082, 1708081237, 22),
      (831816, 1708418198, 19), (853387, 1708451436, 18), (972565, 1708635108, 17), (1140688, 1708894291, 14), (1276754, 1709104121, 12),
      (1279127, 1709107782, 12), (1730276, 1709803937, 5), (1876124, 1710029128, 3), (1916946, 1710092168, 2)])]

def p198_0h : List Nat := []

theorem p198_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 538, byPair 0 30 0⟩ 5 135 21 16 16 [(0, 16)] p198_0h p198_0 0 1 = true := by decide +kernel
theorem p198_0_runs : codes false 135 0 p198_0 = true := by decide +kernel
theorem p198_0_hard : hardAll 0 false 135 0 (p198_0h.filter fun y => Nat.blt ((135+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 198, part 1. -/
def p198_1 : Marks := [
    ([],
      [(2134285, 1710427887, 31), (2265177, 1710630141, 29), (2352976, 1710765837, 28), (2594780, 1711139665, 24), (2938771, 1711473896, 19),
      (3018186, 1711535340, 17), (3454128, 1711872784, 11), (3502528, 1711910263, 10)])]

def p198_1h : List Nat := []

theorem p198_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 538, byPair 0 30 0⟩ 5 135 21 16 16 [(0, 16)] p198_1h p198_1 1 2 = true := by decide +kernel
theorem p198_1_runs : codes false 135 0 p198_1 = true := by decide +kernel
theorem p198_1_hard : hardAll 0 false 135 0 (p198_1h.filter fun y => Nat.blt ((135+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 198, part 2. -/
def p198_2 : Marks := [
    ([],
      [(4337224, 1712557109, 29), (4366363, 1712579707, 29), (4735711, 1712866221, 23), (4805589, 1712920446, 22), (4879361, 1712977699, 21),
      (4962787, 1713042453, 20), (5196513, 1713223908, 16), (5354384, 1713346508, 14), (5675067, 1713595632, 9), (5688953, 1713606422, 9),
      (5750734, 1713654431, 8), (5929104, 1713793062, 5), (6200989, 1714004443, 1)])]

def p198_2h : List Nat := []

theorem p198_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 538, byPair 0 30 0⟩ 5 135 21 16 16 [(0, 16)] p198_2h p198_2 2 3 = true := by decide +kernel
theorem p198_2_runs : codes false 135 0 p198_2 = true := by decide +kernel
theorem p198_2_hard : hardAll 0 false 135 0 (p198_2h.filter fun y => Nat.blt ((135+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 198, part 3. -/
def p198_3 : Marks := [
    ([],
      [(6779813, 1714454718, 24), (7823065, 1715267141, 8), (7864995, 1715299815, 7)])]

def p198_3h : List Nat := []

theorem p198_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 538, byPair 0 30 0⟩ 5 135 21 16 16 [(0, 16)] p198_3h p198_3 3 4 = true := by decide +kernel
theorem p198_3_runs : codes false 135 0 p198_3 = true := by decide +kernel
theorem p198_3_hard : hardAll 0 false 135 0 (p198_3h.filter fun y => Nat.blt ((135+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 199, part 0. -/
def p199_0 : Marks := [
    ([],
      [(682748, 1716773641, 21), (766518, 1716904504, 20), (938365, 1717173034, 17), (1032383, 1717319988, 16), (1185870, 1717559959, 13),
      (1205299, 1717590342, 13), (1948008, 1718752649, 2)])]

def p199_0h : List Nat := []

theorem p199_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 539, byPair 0 30 0⟩ 5 136 21 16 16 [(0, 16)] p199_0h p199_0 0 1 = true := by decide +kernel
theorem p199_0_runs : codes false 136 0 p199_0 = true := by decide +kernel
theorem p199_0_hard : hardAll 0 false 136 0 (p199_0h.filter fun y => Nat.blt ((136+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 199, part 1. -/
def p199_1 : Marks := [
    ([],
      [(2206676, 1719157851, 30), (2256853, 1719236476, 29), (2488105, 1719598931, 26), (2787104, 1719866220, 21), (2943575, 1719988952, 19),
      (3164797, 1720162532, 15), (4162463, 1720946148, 0)])]

def p199_1h : List Nat := []

theorem p199_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 539, byPair 0 30 0⟩ 5 136 21 16 16 [(0, 16)] p199_1h p199_1 1 2 = true := by decide +kernel
theorem p199_1_runs : codes false 136 0 p199_1 = true := by decide +kernel
theorem p199_1_hard : hardAll 0 false 136 0 (p199_1h.filter fun y => Nat.blt ((136+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 199, part 2. -/
def p199_2 : Marks := [
    ([],
      [(4362393, 1721103335, 29), (5026524, 1721625828, 19), (5034388, 1721632018, 19), (5166139, 1721735735, 17), (6160478, 1722519122, 1)])]

def p199_2h : List Nat := []

theorem p199_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 539, byPair 0 30 0⟩ 5 136 21 16 16 [(0, 16)] p199_2h p199_2 2 3 = true := by decide +kernel
theorem p199_2_runs : codes false 136 0 p199_2 = true := by decide +kernel
theorem p199_2_hard : hardAll 0 false 136 0 (p199_2h.filter fun y => Nat.blt ((136+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 199, part 3. -/
def p199_3 : Marks := [
    ([],
      [(7237435, 1723368797, 17), (7310254, 1723426292, 16), (7428866, 1723519952, 14), (7562465, 1723625464, 12), (7793928, 1723808308, 9),
      (8139881, 1724081688, 3), (8141837, 1724083234, 3)])]

def p199_3h : List Nat := []

theorem p199_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 539, byPair 0 30 0⟩ 5 136 21 16 16 [(0, 16)] p199_3h p199_3 3 4 = true := by decide +kernel
theorem p199_3_runs : codes false 136 0 p199_3 = true := by decide +kernel
theorem p199_3_hard : hardAll 0 false 136 0 (p199_3h.filter fun y => Nat.blt ((136+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

end AsIf.Lgamma
