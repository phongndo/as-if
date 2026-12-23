import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf` below `-1/2`: rows of integers times blocks of fractions, the listed inputs, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

def l1_7_0 : Marks := [
    ([],
      [(635210, 1066093112, 0), (650356, 1065881221, 0)]),
    ([(1, (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell))))) .cell))) (.cols (.cols (.cols .cell .cell) (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell)) .cell)))],
      [(4817421, 3172743368, 0), (4821400, 3174655756, 0), (4823129, 3175483133, 0), (4829644, 3178581313, 0), (4834285, 3180026124, 0),
      (4837813, 3180852878, 0), (4837965, 3180888399, 0), (4838109, 3180922045, 0), (4838158, 3180933491, 0), (4840059, 3181376945, 0),
      (4841248, 3181653671, 0), (4842459, 3181935015, 0)])]

def l1_7_0h : List Nat := []

theorem l1_7_0_ok : rowsOk ⟨88, 441, 301, 161, 10, 22, 563, byPair 58 18 42⟩ 10 7 9 7 20 8 7 6 15 10 6 32767 0 2 622592 15 655360 [(0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 15)] [(15, 1)] l1_7_0h l1_7_0 0 2 = true := by decide +kernel
theorem l1_7_0_hard : hardAll 12 true 65 0 l1_7_0h = true := by decide +kernel
theorem l1_7_0_runs : codes true 65 0 l1_7_0 = true := by decide +kernel

def l1_8_0 : Marks := [
    ([(3, (.cols .cell (.cols .cell .cell))), (4, (.cols .cell .cell))],
      [(691026, 1065318533, 2), (698817, 1065117005, 2)]),
    ([(1, (.cols (.cols (.cols .cell .cell) .cell) .cell)), (2, (.cols .cell (.cols .cell .cell))), (3, (.cols (.cols .cell .cell) .cell)),
      (4, (.cols .cell (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols .cell .cell))))],
      [(4856067, 3185062232, 3), (4860430, 3186051798, 3), (4870393, 3187979665, 3), (4870867, 3188032471, 3), (4877789, 3188799560, 3),
      (4913488, 3192640053, 2), (4923738, 3193708553, 1), (4942527, 3195629685, 1)])]

def l1_8_0h : List Nat := []

theorem l1_8_0_ok : rowsOk ⟨88, 441, 301, 161, 10, 22, 563, byPair 58 18 42⟩ 10 9 9 7 20 8 7 6 15 10 6 32767 0 2 655360 17 786432 [(0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (0, 15)] [(15, 4)] l1_8_0h l1_8_0 0 2 = true := by decide +kernel
theorem l1_8_0_hard : hardAll 12 true 65 0 l1_8_0h = true := by decide +kernel
theorem l1_8_0_runs : codes true 65 0 l1_8_0 = true := by decide +kernel

def l1_9_0 : Marks := [
    ([],
      [(799503, 1062701465, 3), (868606, 1061220396, 1), (877471, 1061039516, 1), (885710, 1060873161, 0), (905873, 1060473000, 0)]),
    ([(1, (.cols .cell .cell)), (4, .cell)],
      [(5011078, 3199158680, 3), (5085708, 3202464678, 0), (5092167, 3202737483, 0), (5108770, 3203429603, 0)])]

def l1_9_0h : List Nat := []

theorem l1_9_0_ok : rowsOk ⟨88, 441, 301, 161, 10, 22, 563, byPair 58 18 42⟩ 10 9 9 7 20 8 7 6 15 10 6 32767 0 2 786432 17 917504 [(0, 14), (0, 15)] [(15, 4)] l1_9_0h l1_9_0 0 2 = true := by decide +kernel
theorem l1_9_0_hard : hardAll 12 true 65 0 l1_9_0h = true := by decide +kernel
theorem l1_9_0_runs : codes true 65 0 l1_9_0 = true := by decide +kernel

end AsIf.Lgamma
