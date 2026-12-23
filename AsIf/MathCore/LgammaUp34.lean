import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf`: positive inputs. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 138, part 0. -/
def p138_0 : Marks := [
    ([],
      [(1490439, 1182778604, 18), (1593302, 1182886369, 15)]),
    ([],
      [(2473759, 1183749347, 52), (3262739, 1184530274, 28), (3284441, 1184551850, 27), (3415030, 1184681794, 23), (3689989, 1184955980, 15),
      (4155544, 1185422003, 1)])]

def p138_0h : List Nat := []

theorem p138_0_ok : partOk (fun L => posG 71 18 L 0 2) ⟨71, 380, 151, 86, 5, 23, 490, byPair 0 34 0⟩ 5 75 21 15 15 [(0, 15)] p138_0h p138_0 0 2 = true := by decide +kernel
theorem p138_0_runs : codes false 75 0 p138_0 = true := by decide +kernel
theorem p138_0_hard : hardAll 12 false 75 0 p138_0h = true := by decide +kernel

/-- The exponent field 138, part 1. -/
def p138_1 : Marks := [
    ([],
      [(4462905, 1185730863, 55), (5173944, 1186448854, 34), (5849132, 1187134963, 13), (6109475, 1187400596, 5)]),
    ([],
      [(6594847, 1187897386, 54), (7680913, 1189016028, 21), (7943964, 1189288373, 13), (8139077, 1189490724, 7), (8239985, 1189595487, 4),
      (8315123, 1189673547, 2)])]

def p138_1h : List Nat := []

theorem p138_1_ok : partOk (fun L => posG 71 18 L 0 2) ⟨71, 380, 151, 86, 5, 23, 490, byPair 0 34 0⟩ 5 75 21 15 15 [(0, 15)] p138_1h p138_1 2 4 = true := by decide +kernel
theorem p138_1_runs : codes false 75 0 p138_1 = true := by decide +kernel
theorem p138_1_hard : hardAll 12 false 75 0 p138_1h = true := by decide +kernel

/-- The exponent field 139, part 0. -/
def p139_0 : Marks := [
    ([],
      [(181805, 1190128466, 58), (241161, 1190252260, 56), (1223336, 1191748688, 26), (1335588, 1191867388, 23), (1467126, 1192006689, 19),
      (1662249, 1192213732, 13), (1666324, 1192218060, 13), (1996228, 1192569205, 3)]),
    ([],
      [(2562348, 1193174806, 49), (2703362, 1193326231, 45), (3834363, 1194548611, 10), (3876579, 1194594500, 9), (3905282, 1194625710, 8),
      (4187790, 1194933337, 0), (4192527, 1194938502, 0)])]

def p139_0h : List Nat := []

theorem p139_0_ok : partOk (fun L => posG 72 18 L 0 2) ⟨72, 380, 151, 86, 5, 23, 493, byPair 0 33 0⟩ 5 76 21 15 15 [(0, 15)] p139_0h p139_0 0 2 = true := by decide +kernel
theorem p139_0_runs : codes false 76 0 p139_0 = true := by decide +kernel
theorem p139_0_hard : hardAll 12 false 76 0 p139_0h = true := by decide +kernel

/-- The exponent field 139, part 1. -/
def p139_1 : Marks := [
    ([],
      [(4203552, 1194950523, 63), (4264211, 1195016689, 61), (4354758, 1195115524, 59), (4969632, 1195788779, 40), (5105487, 1195938015, 36),
      (5469420, 1196338634, 25), (5508169, 1196381360, 23), (5778052, 1196679316, 15), (5875767, 1196787354, 12), (6199425, 1197145799, 2)]),
    ([],
      [(6334449, 1197295602, 62), (6339801, 1197301543, 62), (6665170, 1197663172, 52), (6795795, 1197808604, 48), (7318821, 1198392308, 32)])]

def p139_1h : List Nat := []

theorem p139_1_ok : partOk (fun L => posG 72 18 L 0 2) ⟨72, 380, 151, 86, 5, 23, 493, byPair 0 33 0⟩ 5 76 21 15 15 [(0, 15)] p139_1h p139_1 2 4 = true := by decide +kernel
theorem p139_1_runs : codes false 76 0 p139_1 = true := by decide +kernel
theorem p139_1_hard : hardAll 12 false 76 0 p139_1h = true := by decide +kernel

/-- The exponent field 140, part 0. -/
def p140_0 : Marks := [
    ([],
      [(966666, 1200677448, 34), (1351243, 1201116837, 22), (1384354, 1201154757, 21), (1446761, 1201226266, 19)]),
    ([],
      [(2832059, 1202825820, 41), (3218436, 1203275890, 29), (3591366, 1203711822, 18), (3706873, 1203847139, 14)])]

def p140_0h : List Nat := []

theorem p140_0_ok : partOk (fun L => posG 73 18 L 0 2) ⟨73, 380, 151, 86, 5, 23, 495, byPair 0 33 0⟩ 5 77 21 15 15 [(0, 15)] p140_0h p140_0 0 2 = true := by decide +kernel
theorem p140_0_runs : codes false 77 0 p140_0 = true := by decide +kernel
theorem p140_0_hard : hardAll 12 false 77 0 p140_0h = true := by decide +kernel

/-- The exponent field 140, part 1. -/
def p140_1 : Marks := [
    ([],
      [(4372621, 1204629714, 58), (4894795, 1205246571, 42), (4970047, 1205335681, 40), (5677353, 1206175801, 18), (6046689, 1206616270, 7),
      (6075315, 1206650459, 6), (6204705, 1206805081, 2)]),
    ([],
      [(6321841, 1206945184, 63), (6342364, 1206969743, 62), (6482621, 1207137678, 58), (6693224, 1207390152, 51), (6870294, 1207602710, 46),
      (6977980, 1207732103, 43), (7792543, 1208336716, 18), (8004129, 1208464652, 11)])]

def p140_1h : List Nat := []

theorem p140_1_ok : partOk (fun L => posG 73 18 L 0 2) ⟨73, 380, 151, 86, 5, 23, 495, byPair 0 33 0⟩ 5 77 21 15 15 [(0, 15)] p140_1h p140_1 2 4 = true := by decide +kernel
theorem p140_1_runs : codes false 77 0 p140_1 = true := by decide +kernel
theorem p140_1_hard : hardAll 12 false 77 0 p140_1h = true := by decide +kernel

/-- The exponent field 141, part 0. -/
def p141_0 : Marks := [
    ([],
      [(57280, 1208767067, 62), (803714, 1209677136, 39), (1042923, 1209970418, 32), (1432615, 1210449818, 20), (1564297, 1210612253, 16),
      (2009707, 1211163286, 2), (2020965, 1211177245, 2)]),
    ([(62, (.cols .cell .cell))],
      [(2630592, 1211935363, 47), (3142067, 1212574685, 32), (3465131, 1212979970, 22), (3970364, 1213615984, 6)])]

def p141_0h : List Nat := []

theorem p141_0_ok : partOk (fun L => posG 74 18 L 0 2) ⟨74, 380, 151, 86, 5, 23, 497, byPair 0 33 0⟩ 5 78 21 15 15 [(0, 15), (0, 14)] p141_0h p141_0 0 2 = true := by decide +kernel
theorem p141_0_runs : codes false 78 0 p141_0 = true := by decide +kernel
theorem p141_0_hard : hardAll 12 false 78 0 p141_0h = true := by decide +kernel

/-- The exponent field 141, part 1. -/
def p141_1 : Marks := [
    ([],
      [(4356368, 1214103653, 59), (4823160, 1214695335, 44), (4893537, 1214784722, 42), (5269801, 1215263406, 31), (5591864, 1215674166, 21),
      (5952154, 1216134779, 10), (6083040, 1216302392, 6)]),
    ([],
      [(6302348, 1216465865, 63), (6372019, 1216510571, 61), (7132380, 1216999789, 38), (7875660, 1217480270, 15), (7951331, 1217529308, 13)])]

def p141_1h : List Nat := []

theorem p141_1_ok : partOk (fun L => posG 74 18 L 0 2) ⟨74, 380, 151, 86, 5, 23, 497, byPair 0 33 0⟩ 5 78 21 15 15 [(0, 15), (0, 14)] p141_1h p141_1 2 4 = true := by decide +kernel
theorem p141_1_runs : codes false 78 0 p141_1 = true := by decide +kernel
theorem p141_1_hard : hardAll 12 false 78 0 p141_1h = true := by decide +kernel

end AsIf.Lgamma
