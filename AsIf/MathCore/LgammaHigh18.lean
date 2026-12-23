import AsIf.MathCore.LgammaSweep
import AsIf.MathCore.LgammaEnd

/-! Sweeps of `lgammaf`: inputs from `2^70` on. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 246, part 0. -/
def p246_0 : Marks := [
    ([(18, (.cols .cell (.cols .cell (.cols .cell .cell))))],
      [(671414, 2117086687, 21), (968093, 2117469485, 17), (975593, 2117479164, 17), (981124, 2117486303, 17), (1165313, 2117724036, 14),
      (1252322, 2117836357, 12), (1356342, 2117970655, 11), (1383270, 2118005424, 10), (1457474, 2118101242, 9), (1592508, 2118275629, 7),
      (2066551, 2118888045, 0), (2077469, 2118902155, 0)])]

def p246_0h : List Nat := []

theorem p246_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 587, byPair 0 30 0⟩ 5 183 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p246_0h p246_0 0 1 = true := by decide +kernel
theorem p246_0_runs : plain 183 p246_0 = true := by decide +kernel
theorem p246_0_hard : hardAll 0 false 183 0 (p246_0h.filter fun y => Nat.blt ((183+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

/-- The exponent field 246, part 1. -/
def p246_1 : Marks := [
    ([],
      [(2735737, 2119753136, 22), (2766816, 2119793329, 21), (3633557, 2120914776, 8), (3779830, 2121104132, 6)])]

def p246_1h : List Nat := []

theorem p246_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 587, byPair 0 30 0⟩ 5 183 21 16 16 [(0, 16), (0, 15), (0, 14), (0, 13)] p246_1h p246_1 1 2 = true := by decide +kernel
theorem p246_1_runs : plain 183 p246_1 = true := by decide +kernel
theorem p246_1_hard : hardAll 0 false 183 0 (p246_1h.filter fun y => Nat.blt ((183+63)*2^23+y) 0x7c44af4e) = true := by decide +kernel

end AsIf.Lgamma
