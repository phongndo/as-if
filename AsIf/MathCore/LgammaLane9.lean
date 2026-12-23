import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l0_8_0 : Marks := [
    ([(1, (.cols (.cols .cell .cell) .cell)), (2, (.cols .cell (.cols (.cols .cell .cell) .cell)))],
      [(5258502, 1062813014, 31), (5301355, 1062863406, 30), (5340000, 1062913100, 29), (5368662, 1062952592, 28), (5379015, 1062967413, 27),
      (5391795, 1062986120, 27), (5494011, 1063152320, 24), (5509971, 1063180977, 23), (5532338, 1063222393, 23), (5690979, 1063559364, 18),
      (5745869, 1063694253, 16), (5761663, 1063734874, 16), (5861711, 1064011524, 13), (5934152, 1064233404, 10), (5939760, 1064251363, 10),
      (5982688, 1064392634, 9), (6058277, 1064658182, 7), (6095000, 1064795176, 5), (6217569, 1065292239, 2), (6222632, 1065314139, 2)])]

def l0_8_0h : List Nat := []

theorem l0_8_0_ok : rowsOk ⟨88, 550, 211, 116, 7, 23, 672, byPair 58 30 30⟩ 7 13 9 7 24 9 7 6 15 7 6 32767 0 1 5242880 20 6291456 [(0, 12), (0, 13), (0, 14), (0, 15)] [(15, 32)] l0_8_0h l0_8_0 0 1 = true := by decide +kernel
theorem l0_8_0_hard : hardAll 12 true 64 0 l0_8_0h = true := by decide +kernel
theorem l0_8_0_runs : codes true 64 0 l0_8_0 = true := by decide +kernel

def l0_9_0 : Marks := [
    ([(32, .cell)],
      [(6395561, 1065742797, 28), (6570070, 1066231722, 23), (6697050, 1066642654, 19), (6913778, 1067471735, 13), (7039130, 1068039044, 9),
      (7300202, 1069490541, 1)])]

def l0_9_0h : List Nat := []

theorem l0_9_0_ok : rowsOk ⟨88, 550, 241, 131, 8, 23, 672, byPair 58 30 30⟩ 8 13 9 7 24 9 7 6 15 8 6 32767 0 1 6291456 20 7340032 [(0, 15)] [(15, 32)] l0_9_0h l0_9_0 0 1 = true := by decide +kernel
theorem l0_9_0_hard : hardAll 12 true 64 0 l0_9_0h = true := by decide +kernel
theorem l0_9_0_runs : codes true 64 0 l0_9_0 = true := by decide +kernel

def l0_10_0 : Marks := [
    ([(2, (.cols .cell .cell)), (3, (.cols (.cols .cell .cell) .cell))],
      [(7341962, 1069764677, 15), (7425352, 1070355066, 13), (7435174, 1070428706, 13)])]

def l0_10_0h : List Nat := []

theorem l0_10_0_ok : rowsOk ⟨88, 550, 301, 161, 10, 23, 672, byPair 58 30 30⟩ 10 11 9 7 24 9 7 6 15 10 6 32767 0 1 7340032 19 7864320 [(0, 13), (0, 14), (0, 15)] [(15, 16)] l0_10_0h l0_10_0 0 1 = true := by decide +kernel
theorem l0_10_0_hard : hardAll 12 true 64 0 l0_10_0h = true := by decide +kernel
theorem l0_10_0_runs : codes true 64 0 l0_10_0 = true := by decide +kernel

end AsIf.Lgamma
