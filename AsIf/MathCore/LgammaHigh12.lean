import AsIf.MathCore.LgammaSweep
import AsIf.MathCore.LgammaEnd

/-! Sweeps of `lgammaf`: inputs from `2^70` on. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 231, part 0. -/
def p231_0 : Marks := [
    ([],
      [(53420, 1989089217, 31), (245035, 1989305098, 28), (1105556, 1990275394, 15), (1127416, 1990300058, 14), (1449184, 1990663205, 9),
      (1641346, 1990880157, 6), (1712810, 1990960854, 5), (1756174, 1991009825, 5), (1933196, 1991209767, 2)])]

def p231_0h : List Nat := []

theorem p231_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 572, byPair 0 30 0⟩ 5 168 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p231_0h p231_0 0 1 = true := by decide +kernel
theorem p231_0_runs : codes false 168 0 p231_0 = true := by decide +kernel
theorem p231_0_hard : hardAll 0 false 168 0 (p231_0h.filter fun y => Nat.blt ((168+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 231, part 1. -/
def p231_1 : Marks := [
    ([],
      [(2252818, 1991570890, 29), (2604079, 1991967933, 24), (3584247, 1993076762, 9), (3757405, 1993272783, 6)])]

def p231_1h : List Nat := []

theorem p231_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 572, byPair 0 30 0⟩ 5 168 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p231_1h p231_1 1 2 = true := by decide +kernel
theorem p231_1_runs : codes false 168 0 p231_1 = true := by decide +kernel
theorem p231_1_hard : hardAll 0 false 168 0 (p231_1h.filter fun y => Nat.blt ((168+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 231, part 2. -/
def p231_2 : Marks := [
    ([],
      [(4918886, 1994588593, 20), (5042660, 1994728908, 19), (5367618, 1995097381, 14), (5530282, 1995281872, 11), (5563969, 1995320083, 11),
      (5603720, 1995365174, 10), (5857372, 1995652941, 6), (6059688, 1995882520, 3)])]

def p231_2h : List Nat := []

theorem p231_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 572, byPair 0 30 0⟩ 5 168 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p231_2h p231_2 2 3 = true := by decide +kernel
theorem p231_2_runs : codes false 168 0 p231_2 = true := by decide +kernel
theorem p231_2_hard : hardAll 0 false 168 0 (p231_2h.filter fun y => Nat.blt ((168+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 231, part 3. -/
def p231_3 : Marks := [
    ([(27, (.cols (.cols .cell .cell) .cell)), (28, (.cols .cell (.cols .cell (.cols .cell .cell))))],
      [(6773213, 1996590623, 24)])]

def p231_3h : List Nat := []

theorem p231_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 572, byPair 0 30 0⟩ 5 168 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p231_3h p231_3 3 4 = true := by decide +kernel
theorem p231_3_runs : codes false 168 0 p231_3 = true := by decide +kernel
theorem p231_3_hard : hardAll 0 false 168 0 (p231_3h.filter fun y => Nat.blt ((168+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 232, part 0. -/
def p232_0 : Marks := [
    ([],
      [(233606, 1997774209, 28), (277866, 1997824562, 27), (1752733, 1999504383, 5), (1847369, 1999612290, 3), (1879921, 1999649410, 3),
      (1958560, 1999739091, 2), (2038484, 1999830247, 0)])]

def p232_0h : List Nat := []

theorem p232_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 573, byPair 0 30 0⟩ 5 169 21 16 16 [(0, 16), (0, 15), (0, 14)] p232_0h p232_0 0 1 = true := by decide +kernel
theorem p232_0_runs : codes false 169 0 p232_0 = true := by decide +kernel
theorem p232_0_hard : hardAll 0 false 169 0 (p232_0h.filter fun y => Nat.blt ((169+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 232, part 1. -/
def p232_1 : Marks := [
    ([],
      [(2528562, 2000389403, 25), (3053509, 2000988725, 17), (3068834, 2001006228, 17), (3647946, 2001667837, 8), (3669976, 2001693014, 8),
      (4186879, 2002283935, 0)])]

def p232_1h : List Nat := []

theorem p232_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 573, byPair 0 30 0⟩ 5 169 21 16 16 [(0, 16), (0, 15), (0, 14)] p232_1h p232_1 1 2 = true := by decide +kernel
theorem p232_1_runs : codes false 169 0 p232_1 = true := by decide +kernel
theorem p232_1_hard : hardAll 0 false 169 0 (p232_1h.filter fun y => Nat.blt ((169+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 232, part 2. -/
def p232_2 : Marks := [
    ([],
      [(4467427, 2002604795, 27), (4754995, 2002933784, 23), (4969720, 2003179502, 20), (4989488, 2003202126, 19), (5045750, 2003266520, 19),
      (5110443, 2003340566, 18), (5368006, 2003635419, 14), (5638175, 2003944783, 9), (5673859, 2003985650, 9), (5904315, 2004249612, 5)])]

def p232_2h : List Nat := []

theorem p232_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 573, byPair 0 30 0⟩ 5 169 21 16 16 [(0, 16), (0, 15), (0, 14)] p232_2h p232_2 2 3 = true := by decide +kernel
theorem p232_2_runs : codes false 169 0 p232_2 = true := by decide +kernel
theorem p232_2_hard : hardAll 0 false 169 0 (p232_2h.filter fun y => Nat.blt ((169+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 232, part 3. -/
def p232_3 : Marks := [
    ([(30, (.cols .cell (.cols .cell .cell)))],
      [(8261966, 2005915274, 1)])]

def p232_3h : List Nat := []

theorem p232_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 573, byPair 0 30 0⟩ 5 169 21 16 16 [(0, 16), (0, 15), (0, 14)] p232_3h p232_3 3 4 = true := by decide +kernel
theorem p232_3_runs : codes false 169 0 p232_3 = true := by decide +kernel
theorem p232_3_hard : hardAll 0 false 169 0 (p232_3h.filter fun y => Nat.blt ((169+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 233, part 0. -/
def p233_0 : Marks := [
    ([],
      [(1687952, 2007928266, 6), (1923345, 2008199220, 2), (1968115, 2008250763, 1), (1997988, 2008285158, 1)])]

def p233_0h : List Nat := []

theorem p233_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 574, byPair 0 30 0⟩ 5 170 21 16 16 [(0, 16), (0, 15)] p233_0h p233_0 0 1 = true := by decide +kernel
theorem p233_0_runs : codes false 170 0 p233_0 = true := by decide +kernel
theorem p233_0_hard : hardAll 0 false 170 0 (p233_0h.filter fun y => Nat.blt ((170+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 233, part 1. -/
def p233_1 : Marks := [
    ([(16, (.cols .cell .cell))],
      [(2157386, 2008468701, 31), (2509252, 2008874001, 25), (2517272, 2008883242, 25), (2788461, 2009195738, 21), (3090095, 2009543437, 16),
      (3380290, 2009878066, 12), (3671319, 2010213770, 7), (3738211, 2010290946, 6), (3777058, 2010335769, 6), (3861899, 2010433666, 5)])]

def p233_1h : List Nat := []

theorem p233_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 574, byPair 0 30 0⟩ 5 170 21 16 16 [(0, 16), (0, 15)] p233_1h p233_1 1 2 = true := by decide +kernel
theorem p233_1_runs : codes false 170 0 p233_1 = true := by decide +kernel
theorem p233_1_hard : hardAll 0 false 170 0 (p233_1h.filter fun y => Nat.blt ((170+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 233, part 2. -/
def p233_2 : Marks := [
    ([],
      [(4221329, 2010848509, 31), (4286593, 2010923851, 30), (4736916, 2011443862, 23), (4801079, 2011517973, 22), (5126244, 2011893632, 17),
      (5446011, 2012263175, 12), (5512697, 2012340255, 11), (6248280, 2013190827, 0)])]

def p233_2h : List Nat := []

theorem p233_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 574, byPair 0 30 0⟩ 5 170 21 16 16 [(0, 16), (0, 15)] p233_2h p233_2 2 3 = true := by decide +kernel
theorem p233_2_runs : codes false 170 0 p233_2 = true := by decide +kernel
theorem p233_2_hard : hardAll 0 false 170 0 (p233_2h.filter fun y => Nat.blt ((170+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 233, part 3. -/
def p233_3 : Marks := [
    ([],
      [(6641736, 2013455974, 26), (7382814, 2013884880, 15), (7702934, 2014070237, 10), (8378126, 2014461351, 0)])]

def p233_3h : List Nat := []

theorem p233_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 574, byPair 0 30 0⟩ 5 170 21 16 16 [(0, 16), (0, 15)] p233_3h p233_3 3 4 = true := by decide +kernel
theorem p233_3_runs : codes false 170 0 p233_3 = true := by decide +kernel
theorem p233_3_hard : hardAll 0 false 170 0 (p233_3h.filter fun y => Nat.blt ((170+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 234, part 0. -/
def p234_0 : Marks := [
    ([],
      [(46844, 2014521712, 31), (324563, 2014843642, 27), (618816, 2015184890, 22), (632299, 2015200530, 22), (1263831, 2015933439, 12),
      (1424170, 2016119622, 10), (1453960, 2016154217, 9), (1501534, 2016209470, 9), (1647359, 2016378852, 6), (1704557, 2016445299, 5),
      (2061503, 2016860077, 0), (2070998, 2016871112, 0)])]

def p234_0h : List Nat := []

theorem p234_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 575, byPair 0 30 0⟩ 5 171 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p234_0h p234_0 0 1 = true := by decide +kernel
theorem p234_0_runs : codes false 171 0 p234_0 = true := by decide +kernel
theorem p234_0_hard : hardAll 0 false 171 0 (p234_0h.filter fun y => Nat.blt ((171+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 234, part 1. -/
def p234_1 : Marks := [
    ([],
      [(3278496, 2018275640, 13), (4153495, 2019294648, 0)])]

def p234_1h : List Nat := []

theorem p234_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 575, byPair 0 30 0⟩ 5 171 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p234_1h p234_1 1 2 = true := by decide +kernel
theorem p234_1_runs : codes false 171 0 p234_1 = true := by decide +kernel
theorem p234_1_hard : hardAll 0 false 171 0 (p234_1h.filter fun y => Nat.blt ((171+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 234, part 2. -/
def p234_2 : Marks := [
    ([(26, (.cols .cell (.cols .cell (.cols .cell .cell))))],
      [(4565632, 2019774951, 26), (4873129, 2020133440, 21), (4985817, 2020264843, 19), (5043779, 2020332436, 19), (5466788, 2020825857, 12),
      (5603369, 2020985217, 10), (5662830, 2021054600, 9), (5992458, 2021439309, 4), (6183892, 2021658656, 1)])]

def p234_2h : List Nat := []

theorem p234_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 575, byPair 0 30 0⟩ 5 171 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p234_2h p234_2 2 3 = true := by decide +kernel
theorem p234_2_runs : codes false 171 0 p234_2 = true := by decide +kernel
theorem p234_2_hard : hardAll 0 false 171 0 (p234_2h.filter fun y => Nat.blt ((171+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 234, part 3. -/
def p234_3 : Marks := [
    ([],
      [(6491101, 2021838012, 28)])]

def p234_3h : List Nat := []

theorem p234_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 575, byPair 0 30 0⟩ 5 171 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p234_3h p234_3 3 4 = true := by decide +kernel
theorem p234_3_runs : codes false 171 0 p234_3 = true := by decide +kernel
theorem p234_3_hard : hardAll 0 false 171 0 (p234_3h.filter fun y => Nat.blt ((171+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

end AsIf.Lgamma
