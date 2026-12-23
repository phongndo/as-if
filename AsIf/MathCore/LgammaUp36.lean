import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf`: positive inputs. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 145, part 0. -/
def p145_0 : Marks := [
    ([],
      [(96912, 1245310705, 61), (100516, 1245316331, 60), (1244432, 1247111292, 26), (1369733, 1247308978, 22), (1469413, 1247466384, 19),
      (2005225, 1248314626, 2)]),
    ([(36, (.cols (.cols .cell .cell) .cell))],
      [(2467091, 1249048581, 52), (2561579, 1249199040, 49), (2602176, 1249263716, 48), (3638088, 1250411400, 16), (3709153, 1250468430, 14),
      (4062526, 1250752392, 4)])]

def p145_0h : List Nat := []

theorem p145_0_ok : partOk (fun L => posG 78 18 L 0 1) ⟨78, 380, 151, 86, 5, 23, 505, byPair 0 31 0⟩ 5 82 21 15 15 [(0, 15), (0, 14), (0, 13)] p145_0h p145_0 0 2 = true := by decide +kernel
theorem p145_0_runs : codes false 82 0 p145_0 = true := by decide +kernel
theorem p145_0_hard : hardAll 12 false 82 0 p145_0h = true := by decide +kernel

/-- The exponent field 145, part 1. -/
def p145_1 : Marks := [
    ([],
      [(6112563, 1252411607, 5), (6127571, 1252423823, 5), (6282504, 1252550001, 0)]),
    ([],
      [(6377598, 1252627496, 61), (6695214, 1252886606, 51), (7346267, 1253419032, 31), (7981653, 1253940270, 12), (8074991, 1254016972, 9)])]

def p145_1h : List Nat := []

theorem p145_1_ok : partOk (fun L => posG 78 18 L 0 1) ⟨78, 380, 151, 86, 5, 23, 505, byPair 0 31 0⟩ 5 82 21 15 15 [(0, 15), (0, 14), (0, 13)] p145_1h p145_1 2 4 = true := by decide +kernel
theorem p145_1_runs : codes false 82 0 p145_1 = true := by decide +kernel
theorem p145_1_hard : hardAll 12 false 82 0 p145_1h = true := by decide +kernel

/-- The exponent field 146, part 0. -/
def p146_0 : Marks := [
    ([],
      [(51902, 1254360391, 62), (301184, 1254771413, 54), (709753, 1255446993, 42), (1158332, 1256191369, 28), (1527257, 1256805548, 17),
      (1586786, 1256904812, 15), (1850799, 1257345587, 7), (1950260, 1257511861, 4), (1968035, 1257541589, 3)]),
    ([],
      [(2160488, 1257863703, 62), (2302134, 1258101059, 57), (2487728, 1258351808, 52), (3558343, 1259253613, 19)])]

def p146_0h : List Nat := [4019453]

theorem p146_0_ok : partOk (fun L => posG 79 18 L 0 1) ⟨79, 380, 151, 86, 5, 23, 507, byPair 0 31 0⟩ 5 83 21 15 15 [(0, 15), (0, 14)] p146_0h p146_0 0 2 = true := by decide +kernel
theorem p146_0_runs : codes false 83 0 p146_0 = true := by decide +kernel
theorem p146_0_hard : hardAll 12 false 83 0 p146_0h = true := by decide +kernel

/-- The exponent field 146, part 1. -/
def p146_1 : Marks := [
    ([],
      [(4952837, 1260437155, 40), (4954656, 1260438705, 40), (6143287, 1261454777, 4), (6235561, 1261533917, 1)]),
    ([(11, (.cols .cell .cell))],
      [(6431931, 1261702455, 59), (7237065, 1262395152, 35), (7676376, 1262774216, 21), (7900716, 1262968082, 14), (8009190, 1263061890, 11),
      (8029893, 1263079798, 10), (8045773, 1263093536, 10), (8053686, 1263100383, 10)])]

def p146_1h : List Nat := []

theorem p146_1_ok : partOk (fun L => posG 79 18 L 0 1) ⟨79, 380, 151, 86, 5, 23, 507, byPair 0 31 0⟩ 5 83 21 15 15 [(0, 15), (0, 14)] p146_1h p146_1 2 4 = true := by decide +kernel
theorem p146_1_runs : codes false 83 0 p146_1 = true := by decide +kernel
theorem p146_1_hard : hardAll 12 false 83 0 p146_1h = true := by decide +kernel

/-- The exponent field 147, part 0. -/
def p147_0 : Marks := [
    ([(6, (.cols .cell .cell)), (7, (.cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))) .cell))],
      [(148729, 1263648252, 59), (446890, 1264166224, 50), (1383621, 1265801530, 21), (1925614, 1266716365, 5), (1994061, 1266776568, 3)]),
    ([],
      [(2301003, 1267046885, 57), (2411941, 1267144721, 54), (2464824, 1267191385, 52), (2701688, 1267400585, 45), (2931229, 1267603620, 38),
      (2937613, 1267609271, 38), (3416718, 1268034000, 23), (3727945, 1268310557, 14)])]

def p147_0h : List Nat := []

theorem p147_0_ok : partOk (fun L => posG 80 18 L 0 1) ⟨80, 380, 151, 86, 5, 23, 509, byPair 0 31 0⟩ 5 84 21 15 15 [(0, 15), (0, 14), (0, 13), (0, 12), (0, 11), (0, 10)] p147_0h p147_0 0 2 = true := by decide +kernel
theorem p147_0_runs : codes false 84 0 p147_0 = true := by decide +kernel
theorem p147_0_hard : hardAll 12 false 84 0 p147_0h = true := by decide +kernel

/-- The exponent field 147, part 1. -/
def p147_1 : Marks := [
    ([],
      [(4536123, 1269031012, 53), (5080420, 1269518021, 36), (5454844, 1269853837, 25), (5794192, 1270158743, 15), (5900011, 1270253926, 11),
      (5992970, 1270337581, 9)]),
    ([],
      [(6455472, 1270754351, 58), (6503665, 1270797832, 57), (6569012, 1270856803, 55), (6886236, 1271143333, 45), (7035343, 1271278154, 41),
      (7459958, 1271662580, 28), (7603530, 1271792726, 23), (7796630, 1271967893, 18), (8065305, 1272211857, 9), (8092600, 1272236658, 9),
      (8119389, 1272261001, 8)])]

def p147_1h : List Nat := []

theorem p147_1_ok : partOk (fun L => posG 80 18 L 0 1) ⟨80, 380, 151, 86, 5, 23, 509, byPair 0 31 0⟩ 5 84 21 15 15 [(0, 15), (0, 14), (0, 13), (0, 12), (0, 11), (0, 10)] p147_1h p147_1 2 4 = true := by decide +kernel
theorem p147_1_runs : codes false 84 0 p147_1 = true := by decide +kernel
theorem p147_1_hard : hardAll 12 false 84 0 p147_1h = true := by decide +kernel

end AsIf.Lgamma
