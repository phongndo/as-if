import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf`: positive inputs. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 134, part 0. -/
def p134_0 : Marks := [
    ([(55, (.cols .cell .cell))],
      [(125124, 1140484469, 60), (511091, 1141138980, 48), (1212771, 1142006615, 26)]),
    ([],
      [(2342434, 1143430126, 56), (2734072, 1143930770, 44), (2761341, 1143965759, 43), (3108097, 1144412128, 33), (3328187, 1144696808, 26),
      (3469863, 1144880612, 22), (3860166, 1145389153, 10)])]

def p134_0h : List Nat := []

theorem p134_0_ok : partOk (fun L => posG 67 18 L 0 4) ⟨67, 380, 151, 86, 5, 23, 482, byPair 0 36 0⟩ 5 71 21 15 15 [(0, 15), (0, 14)] p134_0h p134_0 0 2 = true := by decide +kernel
theorem p134_0_runs : codes false 71 0 p134_0 = true := by decide +kernel
theorem p134_0_hard : hardAll 12 false 71 0 p134_0h = true := by decide +kernel

/-- The exponent field 134, part 1. -/
def p134_1 : Marks := [
    ([],
      [(4252133, 1145903000, 62), (4459707, 1146176358, 55), (4535505, 1146276388, 53), (4568914, 1146320514, 52), (5065659, 1146979108, 37),
      (5142108, 1147080878, 35), (5194186, 1147150267, 33), (5221496, 1147186675, 32), (5328914, 1147330011, 29), (5912434, 1148112286, 11),
      (6039321, 1148283192, 7), (6192374, 1148489712, 3), (6238134, 1148551536, 1)]),
    ([],
      [(6667498, 1149133360, 52), (6942149, 1149373223, 44), (7694805, 1149888518, 21), (7942455, 1150059043, 13), (7952441, 1150065928, 13),
      (8382083, 1150362913, 0)])]

def p134_1h : List Nat := []

theorem p134_1_ok : partOk (fun L => posG 67 18 L 0 4) ⟨67, 380, 151, 86, 5, 23, 482, byPair 0 36 0⟩ 5 71 21 15 15 [(0, 15), (0, 14)] p134_1h p134_1 2 4 = true := by decide +kernel
theorem p134_1_runs : codes false 71 0 p134_1 = true := by decide +kernel
theorem p134_1_hard : hardAll 12 false 71 0 p134_1h = true := by decide +kernel

/-- The exponent field 135, part 0. -/
def p135_0 : Marks := [
    ([],
      [(228446, 1150684788, 57), (546856, 1151129641, 47), (908863, 1151638850, 36), (1581430, 1152594176, 15), (1719970, 1152792399, 11),
      (2090463, 1153324816, 0)]),
    ([],
      [(2343799, 1153690768, 56), (3021471, 1154676953, 35), (3158816, 1154878072, 31), (3211384, 1154955159, 29), (3326456, 1155124109, 26),
      (3702121, 1155677620, 15), (3886783, 1155950781, 9), (4143641, 1156331891, 1)])]

def p135_0h : List Nat := []

theorem p135_0_ok : partOk (fun L => posG 68 18 L 0 4) ⟨68, 380, 151, 86, 5, 23, 484, byPair 0 35 0⟩ 5 72 21 15 15 [(0, 15)] p135_0h p135_0 0 2 = true := by decide +kernel
theorem p135_0_runs : codes false 72 0 p135_0 = true := by decide +kernel
theorem p135_0_hard : hardAll 12 false 72 0 p135_0h = true := by decide +kernel

/-- The exponent field 135, part 1. -/
def p135_1 : Marks := [
    ([],
      [(4339477, 1156623349, 59), (4345125, 1156631766, 59), (5178593, 1157754243, 33), (5460469, 1157966886, 25), (6016195, 1158388206, 8)]),
    ([],
      [(7346778, 1159407700, 31), (7408152, 1159455074, 29), (8305926, 1160151408, 2)])]

def p135_1h : List Nat := []

theorem p135_1_ok : partOk (fun L => posG 68 18 L 0 4) ⟨68, 380, 151, 86, 5, 23, 484, byPair 0 35 0⟩ 5 72 21 15 15 [(0, 15)] p135_1h p135_1 2 4 = true := by decide +kernel
theorem p135_1_runs : codes false 72 0 p135_1 = true := by decide +kernel
theorem p135_1_hard : hardAll 12 false 72 0 p135_1h = true := by decide +kernel

/-- The exponent field 136, part 0. -/
def p136_0 : Marks := [
    ([],
      [(605110, 1161164753, 45), (690030, 1161298751, 42), (750320, 1161394007, 41), (760368, 1161409892, 40), (1555822, 1162675956, 16)]),
    ([(17, (.cols .cell .cell))],
      [(2161822, 1163651242, 62), (2226233, 1163755425, 60), (2353766, 1163961994, 56), (2519091, 1164230339, 51), (2658372, 1164456897, 46),
      (2889113, 1164833192, 39), (3272391, 1165460846, 28), (3858573, 1166221673, 10), (4015928, 1166351933, 5)])]

def p136_0h : List Nat := []

theorem p136_0_ok : partOk (fun L => posG 69 18 L 0 4) ⟨69, 380, 151, 86, 5, 23, 486, byPair 0 35 0⟩ 5 73 21 15 15 [(0, 15), (0, 14)] p136_0h p136_0 0 2 = true := by decide +kernel
theorem p136_0_runs : codes false 73 0 p136_0 = true := by decide +kernel
theorem p136_0_hard : hardAll 12 false 73 0 p136_0h = true := by decide +kernel

/-- The exponent field 136, part 1. -/
def p136_1 : Marks := [
    ([],
      [(4208231, 1166511463, 63), (4993406, 1167166574, 39), (5490850, 1167584621, 24), (5564846, 1167646999, 22), (6164166, 1168154006, 3)]),
    ([],
      [(6309843, 1168277717, 63), (6951622, 1168824846, 43), (7579455, 1169363339, 24)])]

def p136_1h : List Nat := []

theorem p136_1_ok : partOk (fun L => posG 69 18 L 0 4) ⟨69, 380, 151, 86, 5, 23, 486, byPair 0 35 0⟩ 5 73 21 15 15 [(0, 15), (0, 14)] p136_1h p136_1 2 4 = true := by decide +kernel
theorem p136_1_runs : codes false 73 0 p136_1 = true := by decide +kernel
theorem p136_1_hard : hardAll 12 false 73 0 p136_1h = true := by decide +kernel

/-- The exponent field 137, part 0. -/
def p137_0 : Marks := [
    ([],
      [(458686, 1170859754, 50), (518335, 1170963955, 48), (629454, 1171158335, 44), (843748, 1171534162, 38), (1925413, 1173449603, 5)]),
    ([(52, (.cols .cell .cell))],
      [(2222187, 1173980232, 60), (2933278, 1174832559, 38)])]

def p137_0h : List Nat := []

theorem p137_0_ok : partOk (fun L => posG 70 18 L 0 4) ⟨70, 380, 151, 86, 5, 23, 488, byPair 0 34 0⟩ 5 74 21 15 15 [(0, 15), (0, 14)] p137_0h p137_0 0 2 = true := by decide +kernel
theorem p137_0_runs : codes false 74 0 p137_0 = true := by decide +kernel
theorem p137_0_hard : hardAll 12 false 74 0 p137_0h = true := by decide +kernel

/-- The exponent field 137, part 1. -/
def p137_1 : Marks := [
    ([],
      [(4481480, 1176244605, 55), (5221851, 1176928284, 32), (5394588, 1177088530, 27), (6126859, 1177770811, 5)]),
    ([],
      [(6379020, 1178006839, 61), (7233082, 1178810205, 35), (7414617, 1178981729, 29), (7990428, 1179527494, 12)])]

def p137_1h : List Nat := []

theorem p137_1_ok : partOk (fun L => posG 70 18 L 0 4) ⟨70, 380, 151, 86, 5, 23, 488, byPair 0 34 0⟩ 5 74 21 15 15 [(0, 15), (0, 14)] p137_1h p137_1 2 4 = true := by decide +kernel
theorem p137_1_runs : codes false 74 0 p137_1 = true := by decide +kernel
theorem p137_1_hard : hardAll 12 false 74 0 p137_1h = true := by decide +kernel

end AsIf.Lgamma
