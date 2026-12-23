import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf`: positive inputs. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 196, part 0. -/
def p196_0 : Marks := [
    ([],
      [(1823, 1689999783, 31), (14390, 1690018566, 31), (218348, 1690323488, 28), (358010, 1690532374, 26), (689940, 1691029105, 21),
      (736045, 1691098131, 20), (1039474, 1691552588, 16), (1284132, 1691919246, 12), (1334157, 1691994239, 11), (1981339, 1692965161, 1)])]

def p196_0h : List Nat := []

theorem p196_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 536, byPair 0 30 0⟩ 5 133 21 16 16 [(0, 16)] p196_0h p196_0 0 1 = true := by decide +kernel
theorem p196_0_runs : codes false 133 0 p196_0 = true := by decide +kernel
theorem p196_0_hard : hardAll 12 false 133 0 p196_0h = true := by decide +kernel

/-- The exponent field 196, part 1. -/
def p196_1 : Marks := [
    ([],
      [(2428613, 1693636917, 26), (2668847, 1693997962, 23), (3399809, 1694798161, 12), (3455698, 1694840226, 11), (3481194, 1694859416, 10),
      (3595295, 1694945311, 9), (3794353, 1695095203, 6), (4135646, 1695352315, 0)])]

def p196_1h : List Nat := []

theorem p196_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 536, byPair 0 30 0⟩ 5 133 21 16 16 [(0, 16)] p196_1h p196_1 1 2 = true := by decide +kernel
theorem p196_1_runs : codes false 133 0 p196_1 = true := by decide +kernel
theorem p196_1_hard : hardAll 12 false 133 0 p196_1h = true := by decide +kernel

/-- The exponent field 196, part 2. -/
def p196_2 : Marks := [
    ([],
      [(4554055, 1695667720, 26), (4886128, 1695918194, 21), (5411889, 1696315026, 13), (5634866, 1696483419, 10), (5709542, 1696539826, 8)])]

def p196_2h : List Nat := []

theorem p196_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 536, byPair 0 30 0⟩ 5 133 21 16 16 [(0, 16)] p196_2h p196_2 2 3 = true := by decide +kernel
theorem p196_2_runs : codes false 133 0 p196_2 = true := by decide +kernel
theorem p196_2_hard : hardAll 12 false 133 0 p196_2h = true := by decide +kernel

/-- The exponent field 196, part 3. -/
def p196_3 : Marks := [
    ([],
      [(7704158, 1698048690, 10), (7946782, 1698232500, 6), (8040370, 1698303417, 5)])]

def p196_3h : List Nat := []

theorem p196_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 536, byPair 0 30 0⟩ 5 133 21 16 16 [(0, 16)] p196_3h p196_3 3 4 = true := by decide +kernel
theorem p196_3_runs : codes false 133 0 p196_3 = true := by decide +kernel
theorem p196_3_hard : hardAll 12 false 133 0 p196_3h = true := by decide +kernel

end AsIf.Lgamma
