import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf`: positive inputs. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 142, part 0. -/
def p142_0 : Marks := [
    ([],
      [(157386, 1218017832, 59), (1410682, 1219660553, 20), (1859257, 1220253523, 7), (1968663, 1220398523, 3), (2036856, 1220488975, 1)]),
    ([],
      [(2339081, 1220890515, 56), (2590795, 1221225760, 48), (2613442, 1221255958, 48), (2774695, 1221471145, 43), (2849772, 1221571432, 41),
      (3534327, 1222488693, 20)])]

def p142_0h : List Nat := []

theorem p142_0_ok : partOk (fun L => posG 75 18 L 0 2) ⟨75, 380, 151, 86, 5, 23, 499, byPair 0 33 0⟩ 5 79 21 15 15 [(0, 15)] p142_0h p142_0 0 2 = true := by decide +kernel
theorem p142_0_runs : codes false 79 0 p142_0 = true := by decide +kernel
theorem p142_0_hard : hardAll 12 false 79 0 p142_0h = true := by decide +kernel

/-- The exponent field 142, part 1. -/
def p142_1 : Marks := [
    ([],
      [(4257991, 1223463698, 62), (4389460, 1223641393, 58), (4451203, 1223724904, 56), (4476969, 1223759765, 55), (5170260, 1224700159, 34),
      (5496370, 1224940408, 24)]),
    ([],
      [(6655055, 1225732784, 52), (6940275, 1225928707, 44), (7033363, 1225992724, 41), (7416520, 1226256585, 29), (8353851, 1226904501, 1)])]

def p142_1h : List Nat := []

theorem p142_1_ok : partOk (fun L => posG 75 18 L 0 2) ⟨75, 380, 151, 86, 5, 23, 499, byPair 0 33 0⟩ 5 79 21 15 15 [(0, 15)] p142_1h p142_1 2 4 = true := by decide +kernel
theorem p142_1_runs : codes false 79 0 p142_1 = true := by decide +kernel
theorem p142_1_hard : hardAll 12 false 79 0 p142_1h = true := by decide +kernel

/-- The exponent field 143, part 0. -/
def p143_0 : Marks := [
    ([],
      [(25873, 1226964463, 63), (566800, 1227716683, 46), (604717, 1227769566, 45), (631439, 1227806848, 44), (764639, 1227992833, 40),
      (1207985, 1228613596, 27), (1247319, 1228668796, 25), (1776576, 1229413457, 9)]),
    ([],
      [(2336301, 1230204732, 56), (2511708, 1230453463, 51), (3027825, 1231187355, 35), (3195605, 1231426564, 30), (3413264, 1231737338, 23),
      (3459975, 1231804099, 22), (3672345, 1232107910, 15), (4046898, 1232644870, 4)])]

def p143_0h : List Nat := [3552189, 3984155]

theorem p143_0_ok : partOk (fun L => posG 76 18 L 0 1) ⟨76, 380, 151, 86, 5, 23, 501, byPair 0 31 0⟩ 5 80 21 15 15 [(0, 15)] p143_0h p143_0 0 2 = true := by decide +kernel
theorem p143_0_runs : codes false 80 0 p143_0 = true := by decide +kernel
theorem p143_0_hard : hardAll 12 false 80 0 p143_0h = true := by decide +kernel

/-- The exponent field 143, part 1. -/
def p143_1 : Marks := [
    ([],
      [(4245790, 1232930578, 62), (4362000, 1233097695, 58), (5992459, 1234290604, 9), (6249186, 1234477346, 1)]),
    ([],
      [(6460623, 1234631354, 58), (6741130, 1234835964, 50), (6812397, 1234888000, 48), (6812727, 1234888241, 48), (7765060, 1235585559, 19),
      (8063381, 1235804728, 9), (8155527, 1235872494, 7)])]

def p143_1h : List Nat := []

theorem p143_1_ok : partOk (fun L => posG 76 18 L 0 1) ⟨76, 380, 151, 86, 5, 23, 501, byPair 0 31 0⟩ 5 80 21 15 15 [(0, 15)] p143_1h p143_1 2 4 = true := by decide +kernel
theorem p143_1_runs : codes false 80 0 p143_1 = true := by decide +kernel
theorem p143_1_hard : hardAll 12 false 80 0 p143_1h = true := by decide +kernel

/-- The exponent field 144, part 0. -/
def p144_0 : Marks := [
    ([],
      [(114884, 1236213365, 60), (924564, 1237412021, 35), (1267651, 1237922632, 25), (1381098, 1238091811, 21)]),
    ([],
      [(2420124, 1239648700, 54), (2586225, 1239898778, 49), (2641536, 1239982123, 47), (2693476, 1240060419, 45), (3394867, 1241120656, 24),
      (3922226, 1241717630, 8), (4051868, 1241816258, 4)])]

def p144_0h : List Nat := [553733]

theorem p144_0_ok : partOk (fun L => posG 77 18 L 0 1) ⟨77, 380, 151, 86, 5, 23, 503, byPair 0 31 0⟩ 5 81 21 15 15 [(0, 15), (0, 14)] p144_0h p144_0 0 2 = true := by decide +kernel
theorem p144_0_runs : codes false 81 0 p144_0 = true := by decide +kernel
theorem p144_0_hard : hardAll 12 false 81 0 p144_0h = true := by decide +kernel

/-- The exponent field 144, part 1. -/
def p144_1 : Marks := [
    ([],
      [(4403645, 1242084303, 57), (5478334, 1242906867, 24), (5776884, 1243136317, 15), (5837651, 1243183069, 13), (5909230, 1243238159, 11),
      (5946371, 1243266753, 10)]),
    ([(26, (.cols .cell .cell))],
      [(6331748, 1243563797, 62), (6431304, 1243640638, 59), (8265831, 1245063782, 3)])]

def p144_1h : List Nat := []

theorem p144_1_ok : partOk (fun L => posG 77 18 L 0 1) ⟨77, 380, 151, 86, 5, 23, 503, byPair 0 31 0⟩ 5 81 21 15 15 [(0, 15), (0, 14)] p144_1h p144_1 2 4 = true := by decide +kernel
theorem p144_1_runs : codes false 81 0 p144_1 = true := by decide +kernel
theorem p144_1_hard : hardAll 12 false 81 0 p144_1h = true := by decide +kernel

end AsIf.Lgamma
