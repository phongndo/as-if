import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l0_5_0 : Marks := [
    ([],
      [(2122521, 1068333575, 31), (2286840, 1067761812, 26), (2301886, 1067712247, 25), (2326010, 1067633707, 25), (2441606, 1067272770, 21),
      (2615558, 1066774740, 16), (2677859, 1066608711, 14), (2790255, 1066324682, 10), (3010977, 1065821587, 4), (3015932, 1065811087, 3),
      (3071641, 1065695335, 2), (3097850, 1065642333, 1), (3102196, 1065633633, 1), (3141187, 1065556703, 0)])]

def l0_5_0h : List Nat := []

theorem l0_5_0_ok : rowsOk ⟨88, 550, 211, 116, 7, 23, 672, byPair 58 30 30⟩ 7 13 9 7 24 9 7 6 15 7 6 32767 0 1 2097152 20 3145728 [(0, 15)] [(15, 32)] l0_5_0h l0_5_0 0 1 = true := by decide +kernel
theorem l0_5_0_hard : hardAll 12 true 64 0 l0_5_0h = true := by decide +kernel
theorem l0_5_0_runs : codes true 64 0 l0_5_0 = true := by decide +kernel

def l0_6_0 : Marks := [
    ([(24, (.cols .cell .cell)), (26, .cell)],
      [(3380539, 1064901770, 20), (3384399, 1064889107, 20), (3465330, 1064632001, 18), (3619981, 1064184487, 13), (3626294, 1064167420, 13),
      (3650805, 1064102043, 12), (3679466, 1064027374, 11), (3940517, 1063434209, 4), (4170795, 1063038873, 0)])]

def l0_6_0h : List Nat := []

theorem l0_6_0_ok : rowsOk ⟨88, 550, 223, 122, 7, 23, 672, byPair 58 30 30⟩ 7 12 9 7 24 9 7 7 16 7 7 65535 0 1 3145728 20 4194304 [(0, 14), (0, 15), (0, 16)] [(15, 23), (16, 4), (15, 1)] l0_6_0h l0_6_0 0 1 = true := by decide +kernel
theorem l0_6_0_hard : hardAll 12 true 64 0 l0_6_0h = true := by decide +kernel
theorem l0_6_0_runs : codes true 64 0 l0_6_0 = true := by decide +kernel

def l0_7_0 : Marks := [
    ([(25, (.cols .cell (.cols .cell .cell)))],
      [(4199338, 1062998144, 27), (4226639, 1062960891, 27), (4265937, 1062910194, 26), (4433428, 1062732950, 24), (4443872, 1062723988, 24),
      (4450605, 1062718341, 24), (4498111, 1062681411, 22), (4547230, 1062648614, 21), (4574923, 1062632545, 20), (4642350, 1062600770, 18),
      (4980071, 1062601768, 8), (5031382, 1062625957, 6), (5109851, 1062675653, 4), (5168774, 1062723242, 2), (5236712, 1062789268, 0)])]

def l0_7_0h : List Nat := []

theorem l0_7_0_ok : rowsOk ⟨88, 550, 223, 122, 7, 23, 672, byPair 58 30 30⟩ 7 12 9 7 24 9 7 6 16 7 6 65535 0 1 4194304 20 5242880 [(0, 14), (0, 15), (0, 16)] [(16, 4), (15, 24)] l0_7_0h l0_7_0 0 1 = true := by decide +kernel
theorem l0_7_0_hard : hardAll 12 true 64 0 l0_7_0h = true := by decide +kernel
theorem l0_7_0_runs : codes true 64 0 l0_7_0 = true := by decide +kernel

end AsIf.Lgamma
