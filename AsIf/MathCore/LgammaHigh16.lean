import AsIf.MathCore.LgammaSweep
import AsIf.MathCore.LgammaEnd

/-! Sweeps of `lgammaf`: inputs from `2^70` on. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 244, part 0. -/
def p244_0 : Marks := [
    ([(20, (.cols (.cols (.cols .cell .cell) .cell) .cell))],
      [(49915, 2099325278, 31), (114480, 2099407102, 30), (209762, 2099527869, 28), (341789, 2099695234, 26), (560173, 2099972140, 23),
      (914675, 2100421818, 18), (1089859, 2100644112, 15), (1125348, 2100689152, 14), (1170785, 2100746819, 14), (2070452, 2101889318, 0)])]

def p244_0h : List Nat := []

theorem p244_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 585, byPair 0 30 0⟩ 5 181 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p244_0h p244_0 0 1 = true := by decide +kernel
theorem p244_0_runs : codes false 181 0 p244_0 = true := by decide +kernel
theorem p244_0_hard : hardAll 0 false 181 0 (p244_0h.filter fun y => Nat.blt ((181+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 244, part 1. -/
def p244_1 : Marks := [
    ([],
      [(2102710, 2101930307, 31), (2368930, 2102268633, 27), (3272617, 2103417838, 14), (3758866, 2104036651, 6), (3788815, 2104074776, 6),
      (3937893, 2104264564, 3)])]

def p244_1h : List Nat := []

theorem p244_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 585, byPair 0 30 0⟩ 5 181 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p244_1h p244_1 1 2 = true := by decide +kernel
theorem p244_1_runs : codes false 181 0 p244_1 = true := by decide +kernel
theorem p244_1_hard : hardAll 0 false 181 0 (p244_1h.filter fun y => Nat.blt ((181+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 244, part 2. -/
def p244_2 : Marks := [
    ([],
      [(4265566, 2104681816, 30), (5737345, 2106049073, 8), (6163986, 2106321170, 1)])]

def p244_2h : List Nat := []

theorem p244_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 585, byPair 0 30 0⟩ 5 181 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p244_2h p244_2 2 3 = true := by decide +kernel
theorem p244_2_runs : codes false 181 0 p244_2 = true := by decide +kernel
theorem p244_2_hard : hardAll 0 false 181 0 (p244_2h.filter fun y => Nat.blt ((181+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 244, part 3. -/
def p244_3 : Marks := [
    ([(22, (.cols .cell .cell))],
      [(6724840, 2106679013, 25)])]

def p244_3h : List Nat := []

theorem p244_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 585, byPair 0 30 0⟩ 5 181 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p244_3h p244_3 3 4 = true := by decide +kernel
theorem p244_3_runs : codes false 181 0 p244_3 = true := by decide +kernel
theorem p244_3_hard : hardAll 0 false 181 0 (p244_3h.filter fun y => Nat.blt ((181+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

end AsIf.Lgamma
