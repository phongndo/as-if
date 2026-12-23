import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def lh_3_0 : Marks := [
    ([(1, (.cols (.cols .cell .cell) .cell)), (8, (.cols (.cols .cell .cell) .cell))],
      [(11625908, 1069029260, 14), (11647666, 1069050845, 14), (11698110, 1069101642, 13), (11713962, 1069117824, 13), (11833154, 1069242937, 11),
      (11856827, 1069268517, 11), (11940354, 1069360759, 9), (11991611, 1069418919, 9), (11998331, 1069426634, 8), (12065322, 1069504677, 7),
      (12066483, 1069506047, 7), (12078950, 1069520809, 7), (12258033, 1069741107, 4), (12274863, 1069762623, 4), (12337078, 1069843403, 3),
      (12397967, 1069924395, 2), (12402637, 1069930688, 2), (12527502, 1070103256, 0), (12532234, 1070109964, 0), (12538691, 1070119135, 0),
      (12542963, 1070125217, 0), (12550681, 1070136228, 0)])]

def lh_3_0h : List Nat := [12186499]

theorem lh_3_0_ok : rowsOk ⟨88, 805, 223, 122, 7, 24, 926, byPair 58 30 1⟩ 7 11 9 7 34 9 7 7 16 7 7 65535 0 0 11534336 20 12582912 [(0, 14), (0, 15), (0, 16)] [(16, 16)] lh_3_0h lh_3_0 0 1 = true := by decide +kernel
theorem lh_3_0_hard : hardAll 12 true 63 8388608 lh_3_0h = true := by decide +kernel
theorem lh_3_0_runs : codes true 63 8388608 lh_3_0 = true := by decide +kernel

end AsIf.Lgamma
