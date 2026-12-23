import AsIf.MathCore.LgammaSweep

/-! Sweeps of `lgammaf`: positive inputs. For each part the cut tiles and the listed inputs, the sweep, and the runs of the code. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (Marks)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The exponent field 154, part 0. -/
def p154_0 : Marks := [
    ([],
      [(44776, 1326351585, 31), (55343, 1326363949, 31), (216758, 1326552917, 28), (443202, 1326818331, 25), (456437, 1326833855, 25),
      (475222, 1326855891, 24), (511757, 1326898755, 24), (913657, 1327370899, 18), (1026751, 1327503957, 16), (1258686, 1327777098, 12),
      (1370212, 1327908563, 11)])]

def p154_0h : List Nat := []

theorem p154_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 493, byPair 0 30 0⟩ 5 91 21 16 16 [(0, 16)] p154_0h p154_0 0 1 = true := by decide +kernel
theorem p154_0_runs : codes false 91 0 p154_0 = true := by decide +kernel
theorem p154_0_hard : hardAll 12 false 91 0 p154_0h = true := by decide +kernel

/-- The exponent field 154, part 1. -/
def p154_1 : Marks := [
    ([],
      [(2101573, 1328772613, 31), (2564029, 1329320632, 24), (2800399, 1329601208, 21), (3107259, 1329965923, 16), (3358854, 1330265337, 12),
      (3411046, 1330327490, 11), (3448548, 1330372160, 11), (3703430, 1330675947, 7), (3746238, 1330727002, 6), (3975854, 1331001015, 3),
      (4048177, 1331087377, 2)])]

def p154_1h : List Nat := []

theorem p154_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 493, byPair 0 30 0⟩ 5 91 21 16 16 [(0, 16)] p154_1h p154_1 1 2 = true := by decide +kernel
theorem p154_1_runs : codes false 91 0 p154_1 = true := by decide +kernel
theorem p154_1_hard : hardAll 12 false 91 0 p154_1h = true := by decide +kernel

/-- The exponent field 154, part 2. -/
def p154_2 : Marks := [
    ([],
      [(4393713, 1331500347, 28), (4440785, 1331556651, 28), (5250286, 1332526572, 15), (5706561, 1333074603, 8), (5964798, 1333385182, 4),
      (6019161, 1333450601, 4), (6223723, 1333696879, 1)])]

def p154_2h : List Nat := []

theorem p154_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 493, byPair 0 30 0⟩ 5 91 21 16 16 [(0, 16)] p154_2h p154_2 2 3 = true := by decide +kernel
theorem p154_2_runs : codes false 91 0 p154_2 = true := by decide +kernel
theorem p154_2_hard : hardAll 12 false 91 0 p154_2h = true := by decide +kernel

/-- The exponent field 154, part 3. -/
def p154_3 : Marks := [
    ([],
      [(6716547, 1334039805, 25), (6777175, 1334076381, 24), (6789849, 1334084028, 24), (6886130, 1334142130, 22), (7349069, 1334421765, 15),
      (7712201, 1334641409, 10)])]

def p154_3h : List Nat := []

theorem p154_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 493, byPair 0 30 0⟩ 5 91 21 16 16 [(0, 16)] p154_3h p154_3 3 4 = true := by decide +kernel
theorem p154_3_runs : codes false 91 0 p154_3 = true := by decide +kernel
theorem p154_3_hard : hardAll 12 false 91 0 p154_3h = true := by decide +kernel

/-- The exponent field 155, part 0. -/
def p155_0 : Marks := [
    ([],
      [(32626, 1335090801, 31), (173847, 1335262211, 29), (273906, 1335383747, 27), (365123, 1335494607, 26), (376694, 1335508675, 26),
      (683408, 1335881894, 21), (988048, 1336253233, 16), (1044767, 1336322439, 16), (1337865, 1336680401, 11), (1952410, 1337432721, 2)])]

def p155_0h : List Nat := []

theorem p155_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 494, byPair 0 30 0⟩ 5 92 21 16 16 [(0, 16), (0, 15), (0, 14)] p155_0h p155_0 0 1 = true := by decide +kernel
theorem p155_0_runs : codes false 92 0 p155_0 = true := by decide +kernel
theorem p155_0_hard : hardAll 12 false 92 0 p155_0h = true := by decide +kernel

/-- The exponent field 155, part 1. -/
def p155_1 : Marks := [
    ([],
      [(2117199, 1337634847, 31), (2285397, 1337841323, 29), (2510109, 1338117431, 25), (2591002, 1338216897, 24), (2861110, 1338549290, 20),
      (3401699, 1339215743, 12), (3421969, 1339240763, 11), (3497420, 1339333914, 10), (3708892, 1339595153, 7), (3772750, 1339674086, 6),
      (3802632, 1339711028, 5), (3865511, 1339788780, 5), (4152949, 1340144462, 0)])]

def p155_1h : List Nat := []

theorem p155_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 494, byPair 0 30 0⟩ 5 92 21 16 16 [(0, 16), (0, 15), (0, 14)] p155_1h p155_1 1 2 = true := by decide +kernel
theorem p155_1_runs : codes false 92 0 p155_1 = true := by decide +kernel
theorem p155_1_hard : hardAll 12 false 92 0 p155_1h = true := by decide +kernel

/-- The exponent field 155, part 2. -/
def p155_2 : Marks := [
    ([(8, (.cols .cell (.cols .cell .cell)))],
      [(4268932, 1340288100, 30), (4274901, 1340295493, 30), (4657789, 1340770153, 24), (5054241, 1341262369, 18), (5172817, 1341409729, 17),
      (5299477, 1341567208, 15), (5493297, 1341808330, 12), (5965879, 1342287115, 4)])]

def p155_2h : List Nat := []

theorem p155_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 494, byPair 0 30 0⟩ 5 92 21 16 16 [(0, 16), (0, 15), (0, 14)] p155_2h p155_2 2 3 = true := by decide +kernel
theorem p155_2_runs : codes false 92 0 p155_2 = true := by decide +kernel
theorem p155_2_hard : hardAll 12 false 92 0 p155_2h = true := by decide +kernel

/-- The exponent field 155, part 3. -/
def p155_3 : Marks := [
    ([],
      [(6784668, 1342798176, 24), (8268132, 1343727572, 1)])]

def p155_3h : List Nat := [7245347]

theorem p155_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 494, byPair 0 30 0⟩ 5 92 21 16 16 [(0, 16), (0, 15), (0, 14)] p155_3h p155_3 3 4 = true := by decide +kernel
theorem p155_3_runs : codes false 92 0 p155_3 = true := by decide +kernel
theorem p155_3_hard : hardAll 12 false 92 0 p155_3h = true := by decide +kernel

/-- The exponent field 156, part 0. -/
def p156_0 : Marks := [
    ([],
      [(104270, 1343934275, 30), (251092, 1344118924, 28), (348329, 1344241300, 26), (738504, 1344733016, 20), (953361, 1345004237, 17),
      (1079376, 1345163455, 15), (1334358, 1345485937, 11), (1396389, 1345564454, 10), (1479843, 1345670124, 9), (1642972, 1345876808, 6),
      (1698288, 1345946932, 6), (1713958, 1345966800, 5), (1781370, 1346052289, 4), (1796876, 1346071957, 4), (1868917, 1346163353, 3),
      (1957367, 1346275611, 2)])]

def p156_0h : List Nat := []

theorem p156_0_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 495, byPair 0 30 0⟩ 5 93 21 16 16 [(0, 16)] p156_0h p156_0 0 1 = true := by decide +kernel
theorem p156_0_runs : codes false 93 0 p156_0 = true := by decide +kernel
theorem p156_0_hard : hardAll 12 false 93 0 p156_0h = true := by decide +kernel

/-- The exponent field 156, part 1. -/
def p156_1 : Marks := [
    ([],
      [(2511103, 1346979454, 25), (2522147, 1346993510, 25), (3101078, 1347731294, 16), (3230534, 1347896524, 14), (3304957, 1347991553, 13),
      (3378412, 1348085376, 12), (3536854, 1348287850, 10), (3594577, 1348361646, 9), (3665817, 1348452749, 8), (4145116, 1349066355, 0)])]

def p156_1h : List Nat := []

theorem p156_1_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 495, byPair 0 30 0⟩ 5 93 21 16 16 [(0, 16)] p156_1h p156_1 1 2 = true := by decide +kernel
theorem p156_1_runs : codes false 93 0 p156_1 = true := by decide +kernel
theorem p156_1_hard : hardAll 12 false 93 0 p156_1h = true := by decide +kernel

/-- The exponent field 156, part 2. -/
def p156_2 : Marks := [
    ([],
      [(4238300, 1349185784, 31), (4442481, 1349447625, 28), (4907369, 1350044546, 21), (4990009, 1350150764, 19), (5692171, 1350810208, 9),
      (6251865, 1351171190, 0)])]

def p156_2h : List Nat := []

theorem p156_2_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 495, byPair 0 30 0⟩ 5 93 21 16 16 [(0, 16)] p156_2h p156_2 2 3 = true := by decide +kernel
theorem p156_2_runs : codes false 93 0 p156_2 = true := by decide +kernel
theorem p156_2_hard : hardAll 12 false 93 0 p156_2h = true := by decide +kernel

/-- The exponent field 156, part 3. -/
def p156_3 : Marks := [
    ([],
      [(6467120, 1351310201, 29), (6926705, 1351607324, 22), (7250568, 1351816961, 17), (7275518, 1351833121, 16), (7739331, 1352133736, 9),
      (8069628, 1352348069, 4)])]

def p156_3h : List Nat := []

theorem p156_3_ok : partOk (fun L => farG 56 18 L) ⟨56, 380, 159, 90, 5, 23, 495, byPair 0 30 0⟩ 5 93 21 16 16 [(0, 16)] p156_3h p156_3 3 4 = true := by decide +kernel
theorem p156_3_runs : codes false 93 0 p156_3 = true := by decide +kernel
theorem p156_3_hard : hardAll 12 false 93 0 p156_3h = true := by decide +kernel

end AsIf.Lgamma
