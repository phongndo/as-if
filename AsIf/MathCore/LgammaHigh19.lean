import AsIf.MathCore.LgammaSweep
import AsIf.MathCore.LgammaEnd

/-! Sweeps of `lgammaf`: inputs from `2^70` on. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 247, part 0. -/
def p247_0 : Marks := [
    ([(27, (.cols .cell .cell))],
      [(256493, 2125033818, 28), (334633, 2125135416, 26), (336528, 2125137879, 26), (383370, 2125198788, 26), (435002, 2125265931, 25),
      (861696, 2125820980, 18), (1071555, 2126094081, 15), (1340053, 2126443598, 11), (1757219, 2126986872, 5), (2044534, 2127361198, 0),
      (2072167, 2127397205, 0)])]

def p247_0h : List Nat := []

theorem p247_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 588, byPair 0 30 0⟩ 5 184 21 16 16 [(0, 16), (0, 15), (0, 14)] p247_0h p247_0 0 1 = true := by decide +kernel
theorem p247_0_runs : plain 184 p247_0 = true := by decide +kernel
theorem p247_0_hard : hardAll 0 false 184 0 (p247_0h.filter fun y => Nat.blt ((184+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 247, part 1. -/
def p247_1 : Marks := [
    ([],
      [(2339689, 2127745866, 28), (2362670, 2127775823, 27), (2510367, 2127968366, 25), (3042695, 2128662583, 17), (3283053, 2128976166, 13),
      (3869129, 2129741112, 4), (4153541, 2130112485, 0)])]

def p247_1h : List Nat := []

theorem p247_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 588, byPair 0 30 0⟩ 5 184 21 16 16 [(0, 16), (0, 15), (0, 14)] p247_1h p247_1 1 2 = true := by decide +kernel
theorem p247_1_runs : plain 184 p247_1 = true := by decide +kernel
theorem p247_1_hard : hardAll 0 false 184 0 (p247_1h.filter fun y => Nat.blt ((184+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

end AsIf.Lgamma
