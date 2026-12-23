import AsIf.MathCore.LgammaSweep
import AsIf.MathCore.LgammaEnd

/-! Sweeps of `lgammaf`: inputs from `2^70` on. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 248, part 0. -/
def p248_0 : Marks := [
    ([],
      [(355081, 2133645310, 26), (421356, 2133732208, 25), (537046, 2133883919, 23), (754143, 2134168671, 20), (2064660, 2135889244, 0)])]

def p248_0h : List Nat := []

theorem p248_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 588, byPair 0 30 0⟩ 5 185 21 16 16 [(0, 16)] p248_0h p248_0 0 1 = true := by decide +kernel
theorem p248_0_runs : plain 185 p248_0 = true := by decide +kernel
theorem p248_0_hard : hardAll 0 false 185 0 (p248_0h.filter fun y => Nat.blt ((185+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 248, part 1. -/
def p248_1 : Marks := [
    ([],
      [(2322165, 2136227635, 28), (2529562, 2136500247, 25), (3667476, 2137997044, 8), (3904813, 2138309451, 4)])]

def p248_1h : List Nat := []

theorem p248_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 588, byPair 0 30 0⟩ 5 185 21 16 16 [(0, 16)] p248_1h p248_1 1 2 = true := by decide +kernel
theorem p248_1_runs : plain 185 p248_1 = true := by decide +kernel
theorem p248_1_hard : hardAll 0 false 185 0 (p248_1h.filter fun y => Nat.blt ((185+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 248, part 2. -/
def p248_2 : Marks := [
    ([],
      []),
    ([],
      [])]

def p248_2h : List Nat := []

theorem p248_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 304, 143, 82, 5, 23, 508, byPair 0 30 0⟩ 5 185 17 14 14 [(0, 14)] p248_2h p248_2 32 34 = true := by decide +kernel
theorem p248_2_runs : plain 185 p248_2 = true := by decide +kernel
theorem p248_2_hard : hardAll 0 false 185 0 (p248_2h.filter fun y => Nat.blt ((185+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 248, part 3. -/
def p248_3 : Marks := [
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      []),
    ([],
      [])]

def p248_3h : List Nat := [4501326, 4501327, 4501328, 4501329, 4501330, 4501331, 4501332, 4501333, 4501334, 4501335, 4501336, 4501337, 4501338, 4501339, 4501340, 4501341, 4501342, 4501343, 4501344, 4501345, 4501346, 4501347, 4501348, 4501349, 4501350, 4501351, 4501352, 4501353, 4501354, 4501355, 4501356, 4501357, 4501358, 4501359, 4501360, 4501361, 4501362, 4501363, 4501364, 4501365, 4501366, 4501367, 4501368, 4501369, 4501370, 4501371, 4501372, 4501373, 4501374, 4501375, 4501376, 4501377, 4501378, 4501379, 4501380, 4501381, 4501382, 4501383, 4501384, 4501385, 4501386, 4501387, 4501388, 4501389]

theorem p248_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 228, 135, 78, 5, 23, 429, byPair 0 30 0⟩ 5 185 13 13 13 [(0, 13)] p248_3h p248_3 544 550 = true := by decide +kernel
theorem p248_3_runs : plain 185 p248_3 = true := by decide +kernel
theorem p248_3_hard : hardAll 0 false 185 0 (p248_3h.filter fun y => Nat.blt ((185+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

end AsIf.Lgamma
