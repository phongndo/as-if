import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def lh_6_0 : Marks := [
    ([],
      [(14691459, 1074404047, 31), (14892200, 1074791533, 25), (14986252, 1074989446, 22), (15095336, 1075234024, 19), (15101664, 1075248746, 19),
      (15258111, 1075633494, 14), (15376553, 1075954639, 10), (15465691, 1076216256, 8), (15552677, 1076490558, 5), (15643080, 1076798482, 2),
      (15715462, 1077064314, 0)])]

def lh_6_0h : List Nat := []

theorem lh_6_0_ok : rowsOk ⟨88, 805, 241, 131, 8, 24, 926, byPair 58 30 1⟩ 8 11 9 7 34 9 7 6 15 8 6 32767 0 0 14680064 20 15728640 [(0, 15)] [(15, 32)] lh_6_0h lh_6_0 0 1 = true := by decide +kernel
theorem lh_6_0_hard : hardAll 12 true 63 8388608 lh_6_0h = true := by decide +kernel
theorem lh_6_0_runs : codes true 63 8388608 lh_6_0 = true := by decide +kernel

def lh_7_0 : Marks := [
    ([(2, (.cols .cell .cell)), (4, .cell)],
      [(15756580, 1077223944, 29), (15814924, 1077462391, 27), (15999124, 1078327794, 21), (16029844, 1078492578, 20), (16134670, 1079112496, 17),
      (16181297, 1079422403, 16), (16232573, 1079793213, 14), (16238784, 1079840529, 14), (16383514, 1081135675, 8), (16383980, 1081140586, 8),
      (16440847, 1081788914, 4), (16466456, 1082118019, 2), (16472805, 1082167141, 2), (16494792, 1082323075, 1)])]

def lh_7_0h : List Nat := []

theorem lh_7_0_ok : rowsOk ⟨88, 805, 301, 161, 10, 24, 926, byPair 58 30 1⟩ 10 11 9 7 34 9 7 6 15 10 6 32767 0 0 15728640 20 16515072 [(0, 13), (0, 14), (0, 15)] [(15, 18), (14, 12)] lh_7_0h lh_7_0 0 1 = true := by decide +kernel
theorem lh_7_0_hard : hardAll 12 true 63 8388608 lh_7_0h = true := by decide +kernel
theorem lh_7_0_runs : codes true 63 8388608 lh_7_0 = true := by decide +kernel

end AsIf.Lgamma
