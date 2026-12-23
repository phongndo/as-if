import AsIf.MathCore.LgammaSweep
import AsIf.MathCore.LgammaEnd

/-! Sweeps of `lgammaf`: inputs from `2^70` on. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 245, part 0. -/
def p245_0 : Marks := [
    ([],
      [(142633, 2107923788, 29), (314886, 2108143999, 27), (381775, 2108229524, 26), (1287806, 2109388760, 12), (1791022, 2110033189, 4),
      (2025630, 2110333768, 1)])]

def p245_0h : List Nat := []

theorem p245_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 586, byPair 0 30 0⟩ 5 182 21 16 16 [(0, 16), (0, 15), (0, 14)] p245_0h p245_0 0 1 = true := by decide +kernel
theorem p245_0_runs : plain 182 p245_0 = true := by decide +kernel
theorem p245_0_hard : hardAll 0 false 182 0 (p245_0h.filter fun y => Nat.blt ((182+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 245, part 1. -/
def p245_1 : Marks := [
    ([],
      [(2498154, 2110939410, 25), (2659017, 2111145666, 23), (2712458, 2111214195, 22), (2852436, 2111393712, 20), (2996749, 2111578816, 18),
      (3425982, 2112129545, 11), (3568438, 2112312379, 9), (3681237, 2112457168, 7), (3788337, 2112594656, 6), (4136967, 2113042309, 0)])]

def p245_1h : List Nat := []

theorem p245_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 586, byPair 0 30 0⟩ 5 182 21 16 16 [(0, 16), (0, 15), (0, 14)] p245_1h p245_1 1 2 = true := by decide +kernel
theorem p245_1_runs : plain 182 p245_1 = true := by decide +kernel
theorem p245_1_hard : hardAll 0 false 182 0 (p245_1h.filter fun y => Nat.blt ((182+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 245, part 2. -/
def p245_2 : Marks := [
    ([(22, (.cols (.cols .cell .cell) .cell))],
      [(4235305, 2113168606, 31), (4281454, 2113227880, 30), (4289178, 2113237801, 30), (4518148, 2113531932, 27), (4565923, 2113593312, 26),
      (4588743, 2113622631, 25), (5313502, 2114241667, 14), (5857415, 2114591392, 6)])]

def p245_2h : List Nat := []

theorem p245_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 586, byPair 0 30 0⟩ 5 182 21 16 16 [(0, 16), (0, 15), (0, 14)] p245_2h p245_2 2 3 = true := by decide +kernel
theorem p245_2_runs : plain 182 p245_2 = true := by decide +kernel
theorem p245_2_hard : hardAll 0 false 182 0 (p245_2h.filter fun y => Nat.blt ((182+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 245, part 3. -/
def p245_3 : Marks := [
    ([],
      [(6676202, 2115118162, 26), (7006603, 2115330826, 21)])]

def p245_3h : List Nat := []

theorem p245_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 586, byPair 0 30 0⟩ 5 182 21 16 16 [(0, 16), (0, 15), (0, 14)] p245_3h p245_3 3 4 = true := by decide +kernel
theorem p245_3_runs : plain 182 p245_3 = true := by decide +kernel
theorem p245_3_hard : hardAll 0 false 182 0 (p245_3h.filter fun y => Nat.blt ((182+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

end AsIf.Lgamma
