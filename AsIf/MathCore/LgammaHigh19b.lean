import AsIf.MathCore.LgammaSweep
import AsIf.MathCore.LgammaEnd

/-! Sweeps of `lgammaf`: inputs from `2^70` on. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 247, part 2. -/
def p247_2 : Marks := [
    ([(26, (.cols (.cols .cell .cell) .cell))],
      [(4218118, 2130196821, 31), (4234646, 2130218406, 31), (4407513, 2130444195, 28), (4539988, 2130617251, 26), (4863518, 2130873205, 21),
      (5689321, 2131412979, 9), (5724514, 2131435991, 8)])]

def p247_2h : List Nat := []

theorem p247_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 588, byPair 0 30 0⟩ 5 184 21 16 16 [(0, 16), (0, 15), (0, 14)] p247_2h p247_2 2 3 = true := by decide +kernel
theorem p247_2_runs : plain 184 p247_2 = true := by decide +kernel
theorem p247_2_hard : hardAll 0 false 184 0 (p247_2h.filter fun y => Nat.blt ((184+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 247, part 3. -/
def p247_3 : Marks := [
    ([],
      [(6373431, 2131860427, 30), (6794506, 2132135957, 24), (8044214, 2132954233, 5), (8119090, 2133003285, 4)])]

def p247_3h : List Nat := []

theorem p247_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 588, byPair 0 30 0⟩ 5 184 21 16 16 [(0, 16), (0, 15), (0, 14)] p247_3h p247_3 3 4 = true := by decide +kernel
theorem p247_3_runs : plain 184 p247_3 = true := by decide +kernel
theorem p247_3_hard : hardAll 0 false 184 0 (p247_3h.filter fun y => Nat.blt ((184+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

end AsIf.Lgamma
