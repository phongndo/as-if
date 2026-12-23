import AsIf.MathCore.LgammaSweep
import AsIf.MathCore.LgammaEnd

/-! Sweeps of `lgammaf`: inputs from `2^70` on. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 246, part 2. -/
def p246_2 : Marks := [
    ([(24, (.cols (.cols .cell .cell) .cell))],
      [(4651490, 2122233088, 25), (5259927, 2122669746, 15), (5392041, 2122755388, 13), (5606805, 2122894631, 10)])]

def p246_2h : List Nat := [5570329]

theorem p246_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 587, byPair 0 30 0⟩ 5 183 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p246_2h p246_2 2 3 = true := by decide +kernel
theorem p246_2_runs : plain 183 p246_2 = true := by decide +kernel
theorem p246_2_hard : hardAll 0 false 183 0 (p246_2h.filter fun y => Nat.blt ((183+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 246, part 3. -/
def p246_3 : Marks := [
    ([],
      [(6827714, 2123686684, 23), (7643928, 2124216626, 11), (8152206, 2124546800, 3), (8371905, 2124689552, 0)])]

def p246_3h : List Nat := []

theorem p246_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 587, byPair 0 30 0⟩ 5 183 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p246_3h p246_3 3 4 = true := by decide +kernel
theorem p246_3_runs : plain 183 p246_3 = true := by decide +kernel
theorem p246_3_hard : hardAll 0 false 183 0 (p246_3h.filter fun y => Nat.blt ((183+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

end AsIf.Lgamma
