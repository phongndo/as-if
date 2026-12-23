import AsIf.MathCore.LgammaSweep
import AsIf.MathCore.LgammaEnd

/-! Sweeps of `lgammaf`: inputs from `2^70` on. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 200, part 0. -/
def p200_0 : Marks := [
    ([],
      [(97542, 1724432563, 30), (205572, 1724603445, 28), (246426, 1724668079, 28), (580434, 1725196728, 23), (580758, 1725197240, 23),
      (668772, 1725336609, 21), (930237, 1725750792, 17), (1031568, 1725911371, 16), (1034278, 1725915666, 16), (1167388, 1726126659, 14),
      (1595389, 1726805469, 7), (1606231, 1726822672, 7), (1892286, 1727276688, 3)])]

def p200_0h : List Nat := []

theorem p200_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 540, byPair 0 30 0⟩ 5 137 21 16 16 [(0, 16), (0, 15)] p200_0h p200_0 0 1 = true := by decide +kernel
theorem p200_0_runs : codes false 137 0 p200_0 = true := by decide +kernel
theorem p200_0_hard : hardAll 0 false 137 0 (p200_0h.filter fun y => Nat.blt ((137+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 200, part 1. -/
def p200_1 : Marks := [
    ([],
      [(2247135, 1727840234, 29), (2428010, 1728090439, 26), (3556464, 1728987991, 9), (3596198, 1729019625, 9), (3657720, 1729068612, 8),
      (3924319, 1729280943, 4)])]

def p200_1h : List Nat := []

theorem p200_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 540, byPair 0 30 0⟩ 5 137 21 16 16 [(0, 16), (0, 15)] p200_1h p200_1 1 2 = true := by decide +kernel
theorem p200_1_runs : codes false 137 0 p200_1 = true := by decide +kernel
theorem p200_1_hard : hardAll 0 false 137 0 (p200_1h.filter fun y => Nat.blt ((137+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 200, part 2. -/
def p200_2 : Marks := [
    ([(9, (.cols .cell .cell))],
      [(4562580, 1729789648, 26), (4962483, 1730108628, 20), (5363949, 1730429045, 14)])]

def p200_2h : List Nat := []

theorem p200_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 540, byPair 0 30 0⟩ 5 137 21 16 16 [(0, 16), (0, 15)] p200_2h p200_2 2 3 = true := by decide +kernel
theorem p200_2_runs : codes false 137 0 p200_2 = true := by decide +kernel
theorem p200_2_hard : hardAll 0 false 137 0 (p200_2h.filter fun y => Nat.blt ((137+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 200, part 3. -/
def p200_3 : Marks := [
    ([],
      [(6495832, 1731333387, 28), (6590597, 1731409164, 27), (6726173, 1731517591, 25), (6861789, 1731626068, 23), (7054866, 1731780541, 20),
      (7241861, 1731930185, 17), (7595050, 1732212920, 12), (7692888, 1732291262, 10), (8006021, 1732542063, 5), (8041583, 1732570552, 5)])]

def p200_3h : List Nat := []

theorem p200_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 540, byPair 0 30 0⟩ 5 137 21 16 16 [(0, 16), (0, 15)] p200_3h p200_3 3 4 = true := by decide +kernel
theorem p200_3_runs : codes false 137 0 p200_3 = true := by decide +kernel
theorem p200_3_hard : hardAll 0 false 137 0 (p200_3h.filter fun y => Nat.blt ((137+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 201, part 0. -/
def p201_0 : Marks := [
    ([],
      [(138502, 1733070660, 29), (181891, 1733140235, 29), (378765, 1733456007, 26), (621175, 1733845004, 22), (799547, 1734131370, 19),
      (820297, 1734164690, 19), (1303438, 1734940917, 12), (1598353, 1735415106, 7), (1610441, 1735434549, 7), (1708273, 1735591916, 5),
      (1708618, 1735592470, 5), (1853473, 1735825531, 3), (2085038, 1736198233, 0)])]

def p201_0h : List Nat := []

theorem p201_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 541, byPair 0 30 0⟩ 5 138 21 16 16 [(0, 16), (0, 15)] p201_0h p201_0 0 1 = true := by decide +kernel
theorem p201_0_runs : codes false 138 0 p201_0 = true := by decide +kernel
theorem p201_0_hard : hardAll 0 false 138 0 (p201_0h.filter fun y => Nat.blt ((138+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 201, part 1. -/
def p201_1 : Marks := [
    ([(24, (.cols .cell .cell)), (29, (.cols .cell .cell))],
      [(2400813, 1736574292, 27), (2404600, 1736577341, 27), (2563786, 1736705566, 24), (2640466, 1736767345, 23), (2647688, 1736773164, 23),
      (2667786, 1736789358, 23), (2687820, 1736805501, 22), (3913295, 1737794004, 4)])]

def p201_1h : List Nat := []

theorem p201_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 541, byPair 0 30 0⟩ 5 138 21 16 16 [(0, 16), (0, 15)] p201_1h p201_1 1 2 = true := by decide +kernel
theorem p201_1_runs : codes false 138 0 p201_1 = true := by decide +kernel
theorem p201_1_hard : hardAll 0 false 138 0 (p201_1h.filter fun y => Nat.blt ((138+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 201, part 2. -/
def p201_2 : Marks := [
    ([(11, (.cols .cell .cell))],
      [(4289493, 1738097849, 30), (4332941, 1738132952, 29), (4345871, 1738143398, 29), (4494567, 1738263555, 27), (5945234, 1739437150, 5)])]

def p201_2h : List Nat := []

theorem p201_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 541, byPair 0 30 0⟩ 5 138 21 16 16 [(0, 16), (0, 15)] p201_2h p201_2 2 3 = true := by decide +kernel
theorem p201_2_runs : codes false 138 0 p201_2 = true := by decide +kernel
theorem p201_2_hard : hardAll 0 false 138 0 (p201_2h.filter fun y => Nat.blt ((138+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 201, part 3. -/
def p201_3 : Marks := [
    ([],
      [(7033331, 1740318944, 20), (7058926, 1740339702, 20), (7224415, 1740473925, 17), (7228053, 1740476877, 17), (7314888, 1740547318, 16),
      (7513114, 1740708148, 13), (8081790, 1741169754, 4), (8136402, 1741214099, 3)])]

def p201_3h : List Nat := []

theorem p201_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 541, byPair 0 30 0⟩ 5 138 21 16 16 [(0, 16), (0, 15)] p201_3h p201_3 3 4 = true := by decide +kernel
theorem p201_3_runs : codes false 138 0 p201_3 = true := by decide +kernel
theorem p201_3_hard : hardAll 0 false 138 0 (p201_3h.filter fun y => Nat.blt ((138+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 202, part 0. -/
def p202_0 : Marks := [
    ([(18, (.cols .cell .cell)), (30, (.cols .cell .cell))],
      [(38660, 1741481741, 31), (135724, 1741639459, 29), (143571, 1741652210, 29), (194842, 1741735535, 29), (214552, 1741767571, 28),
      (225611, 1741785546, 28), (319894, 1741938808, 27), (424155, 1742108328, 25), (858494, 1742814938, 18), (866408, 1742827819, 18),
      (926696, 1742925952, 17), (940414, 1742948283, 17), (976664, 1743007297, 17), (1920223, 1744544854, 2), (1937322, 1744572742, 2)])]

def p202_0h : List Nat := []

theorem p202_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 542, byPair 0 30 0⟩ 5 139 21 16 16 [(0, 16), (0, 15)] p202_0h p202_0 0 1 = true := by decide +kernel
theorem p202_0_runs : codes false 139 0 p202_0 = true := by decide +kernel
theorem p202_0_hard : hardAll 0 false 139 0 (p202_0h.filter fun y => Nat.blt ((139+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 202, part 1. -/
def p202_1 : Marks := [
    ([],
      [(2359848, 1745046319, 27), (2524648, 1745180841, 25), (2565301, 1745214031, 24), (2712119, 1745333916, 22), (2731576, 1745349806, 22),
      (3568635, 1746033900, 9), (3880668, 1746289151, 4)])]

def p202_1h : List Nat := []

theorem p202_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 542, byPair 0 30 0⟩ 5 139 21 16 16 [(0, 16), (0, 15)] p202_1h p202_1 1 2 = true := by decide +kernel
theorem p202_1_runs : codes false 139 0 p202_1 = true := by decide +kernel
theorem p202_1_hard : hardAll 0 false 139 0 (p202_1h.filter fun y => Nat.blt ((139+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 202, part 2. -/
def p202_2 : Marks := [
    ([],
      [(5214454, 1747381578, 16), (5497649, 1747613798, 12), (5568076, 1747671562, 11), (5658342, 1747745605, 9)])]

def p202_2h : List Nat := [4570228, 6290766]

theorem p202_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 542, byPair 0 30 0⟩ 5 139 21 16 16 [(0, 16), (0, 15)] p202_2h p202_2 2 3 = true := by decide +kernel
theorem p202_2_runs : codes false 139 0 p202_2 = true := by decide +kernel
theorem p202_2_hard : hardAll 0 false 139 0 (p202_2h.filter fun y => Nat.blt ((139+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 202, part 3. -/
def p202_3 : Marks := [
    ([],
      [(6687901, 1748590767, 25), (6725596, 1748621731, 25), (6793860, 1748677812, 24), (6980838, 1748831442, 21), (7136143, 1748959075, 19),
      (7346166, 1749131714, 15), (7558698, 1749306461, 12), (8354951, 1749961542, 0)])]

def p202_3h : List Nat := []

theorem p202_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 542, byPair 0 30 0⟩ 5 139 21 16 16 [(0, 16), (0, 15)] p202_3h p202_3 3 4 = true := by decide +kernel
theorem p202_3_runs : codes false 139 0 p202_3 = true := by decide +kernel
theorem p202_3_hard : hardAll 0 false 139 0 (p202_3h.filter fun y => Nat.blt ((139+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

end AsIf.Lgamma
