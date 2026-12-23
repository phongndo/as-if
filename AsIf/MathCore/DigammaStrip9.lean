import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades left37, left38, left39, left40, left41, left42. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def left37_5Hard : List Nat := []

def left37_5Cuts : Marks := [([], []),
  ([], [])]

theorem left37_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 381, byValue 12⟩ .left 14 5 8 3 37 19 14 14 [(0, 14)] left37_5Hard left37_5Cuts 10 12 =
  true := by decide +kernel

theorem left37_5Table : tinyAll true 37 left37_5Hard = true := by decide +kernel

def left37_6Hard : List Nat := [6483115]

def left37_6Cuts : Marks := [([], []),
  ([], [])]

theorem left37_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 381, byValue 12⟩ .left 14 5 8 3 37 19 14 14 [(0, 14)] left37_6Hard left37_6Cuts 12 14 =
  true := by decide +kernel

theorem left37_6Table : tinyAll true 37 left37_6Hard = true := by decide +kernel

def left37_7Hard : List Nat := []

def left37_7Cuts : Marks := [([], []),
  ([], [])]

theorem left37_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 381, byValue 12⟩ .left 14 5 8 3 37 19 14 14 [(0, 14)] left37_7Hard left37_7Cuts 14 16 =
  true := by decide +kernel

theorem left37_7Table : tinyAll true 37 left37_7Hard = true := by decide +kernel

def left38_0Hard : List Nat := []

def left38_0Cuts : Marks := [([(20, .cols .cell .cell), (32, .cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) .cell)], [(4867, 1283447296, 31), (19195,
  1283418722, 30), (59269, 1283339317, 28), (199902, 1283066526, 19), (209483, 1283048265, 19), (212915, 1283041735, 19), (238608, 1282993007, 17),
  (247071, 1282977020, 16), (249515, 1282972408, 16), (294304, 1282888366, 14), (344870, 1282794520, 10), (514629, 1282487260, 0), (515181,
  1282486279, 0)]),
  ([], [(532085, 1282456328, 31), (642445, 1282263537, 24), (675189, 1282207239, 22), (807209, 1281984319, 14), (826779, 1281951818, 13), (858547,
  1281899353, 11), (862664, 1281892579, 11), (885126, 1281855733, 9), (938499, 1281768891, 6), (1031936, 1281619231, 1)])]

theorem left38_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 380, nearZero⟩ .left 14 5 8 3 38 19 14 14 [(0, 9), (0, 10), (0, 11), (0, 12), (0, 13),
  (0, 14)] left38_0Hard left38_0Cuts 0 2 = true := by decide +kernel

theorem left38_0Table : hardAll true 38 0 left38_0Hard = true := by decide +kernel

theorem left38_0Codes : codes true 38 0 left38_0Cuts = true := by decide +kernel

def left38_1Hard : List Nat := []

def left38_1Cuts : Marks := [([], [(1128087, 1281468291, 27), (1129642, 1281465875, 27), (1154623, 1281427170, 25), (1306574, 1281196038, 16), (1312794, 1281186731, 15),
  (1378075, 1281089765, 11), (1566638, 1280816825, 0)]),
  ([], [(1590683, 1280782763, 30), (1591615, 1280781445, 30), (1690867, 1280642588, 24), (1761039, 1280546053, 20), (1889809, 1280372333, 12), (1946036,
  1280297838, 9), (1981865, 1280250789, 7)])]

theorem left38_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 380, nearZero⟩ .left 14 5 8 3 38 19 14 14 [(0, 14)] left38_1Hard left38_1Cuts 2 4 = true
  := by decide +kernel

theorem left38_1Table : hardAll true 38 0 left38_1Hard = true := by decide +kernel

theorem left38_1Codes : codes true 38 0 left38_1Cuts = true := by decide +kernel

def left38_2Hard : List Nat := []

def left38_2Cuts : Marks := [([], [(2102081, 1280095275, 31), (2115833, 1280077712, 30), (2123267, 1280068236, 30), (2228394, 1279935668, 23), (2345529, 1279791015, 16),
  (2432243, 1279685946, 11), (2462126, 1279650128, 9), (2474836, 1279634953, 8), (2516122, 1279585904, 6), (2564061, 1279529415, 3)]),
  ([(19, .cols .cell .cell)], [(2676819, 1279398476, 28), (2738116, 1279328408, 24), (2793672, 1279265568, 21), (2841909, 1279211510, 18), (2843456,
  1279209784, 18), (2846867, 1279205980, 18), (2857400, 1279194247, 17), (2915236, 1279130218, 14)])]

theorem left38_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 380, nearZero⟩ .left 14 5 8 3 38 19 14 14 [(0, 13), (0, 14)] left38_2Hard left38_2Cuts 4
  6 = true := by decide +kernel

theorem left38_2Table : hardAll true 38 0 left38_2Hard = true := by decide +kernel

theorem left38_2Codes : codes true 38 0 left38_2Cuts = true := by decide +kernel

def left38_3Hard : List Nat := []

def left38_3Cuts : Marks := [([], [(3276398, 1278744738, 24), (3297662, 1278722786, 22), (3483281, 1278534492, 11), (3520748, 1278497196, 9), (3598215, 1278420825, 4)]),
  ([], [(3753466, 1278270702, 26), (3834977, 1278193410, 21), (3960830, 1278076075, 14), (4141580, 1277911681, 3)])]

theorem left38_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 380, nearZero⟩ .left 14 5 8 3 38 19 14 14 [(0, 14)] left38_3Hard left38_3Cuts 6 8 = true
  := by decide +kernel

theorem left38_3Table : hardAll true 38 0 left38_3Hard = true := by decide +kernel

theorem left38_3Codes : codes true 38 0 left38_3Cuts = true := by decide +kernel

def left38_4Hard : List Nat := []

def left38_4Cuts : Marks := [([], [(4376892, 1277704639, 20), (4481278, 1277615218, 14), (4553017, 1277554600, 10)]),
  ([], [(4748729, 1277392595, 30), (4804479, 1277347325, 26), (4912295, 1277260856, 20), (4947237, 1277233132, 18), (4952482, 1277228982, 17), (4963505,
  1277220273, 17), (5007716, 1277185488, 14), (5016505, 1277178599, 13)])]

theorem left38_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 380, nearZero⟩ .left 14 5 8 3 38 19 14 14 [(0, 14)] left38_4Hard left38_4Cuts 8 10 =
  true := by decide +kernel

theorem left38_4Table : hardAll true 38 0 left38_4Hard = true := by decide +kernel

theorem left38_4Codes : codes true 38 0 left38_4Cuts = true := by decide +kernel

def left38_5Hard : List Nat := []

def left38_5Cuts : Marks := [([], [(5424476, 1276868517, 20), (5613129, 1276731239, 9), (5720189, 1276654967, 2)]),
  ([], [(5993523, 1276465388, 18), (6244379, 1276297631, 2), (6265576, 1276283719, 1)])]

theorem left38_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 380, nearZero⟩ .left 14 5 8 3 38 19 14 14 [(0, 14)] left38_5Hard left38_5Cuts 10 12 =
  true := by decide +kernel

theorem left38_5Table : hardAll true 38 0 left38_5Hard = true := by decide +kernel

theorem left38_5Codes : codes true 38 0 left38_5Cuts = true := by decide +kernel

def left38_6Hard : List Nat := []

def left38_6Cuts : Marks := [([], [(6800384, 1275945564, 0)]),
  ([], [(6932205, 1275865841, 24), (7085849, 1275774634, 15), (7086516, 1275774241, 15), (7182758, 1275718032, 9), (7190913, 1275713301, 9)])]

theorem left38_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 380, nearZero⟩ .left 14 5 8 3 38 19 14 14 [(0, 14)] left38_6Hard left38_6Cuts 12 14 =
  true := by decide +kernel

theorem left38_6Table : hardAll true 38 0 left38_6Hard = true := by decide +kernel

theorem left38_6Codes : codes true 38 0 left38_6Cuts = true := by decide +kernel

def left38_7Hard : List Nat := []

def left38_7Cuts : Marks := [([], [(7392372, 1275597980, 28), (7494757, 1275540492, 22)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], [(8263146, 1275131620, 7), (8313330, 1275106224, 4)])]

theorem left38_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 380, nearZero⟩ .left 14 5 8 3 38 19 14 14 [(0, 11), (0, 12), (0, 13), (0, 14)]
  left38_7Hard left38_7Cuts 14 16 = true := by decide +kernel

theorem left38_7Table : hardAll true 38 0 left38_7Hard = true := by decide +kernel

theorem left38_7Codes : codes true 38 0 left38_7Cuts = true := by decide +kernel

def left39_0Hard : List Nat := []

def left39_0Cuts : Marks := [([(31, .cell), (32, .cols .cell .cell)], [(55623, 1274957902, 28), (210169, 1274658351, 19), (316130, 1274459117, 12), (369547, 1274360507, 9),
  (451163, 1274212142, 4), (464933, 1274187380, 3), (500923, 1274123023, 1)]),
  ([], [(525665, 1274079081, 31), (586153, 1273972675, 28), (607277, 1273935851, 26), (679316, 1273811564, 22), (724654, 1273734351, 19), (783159,
  1273635842, 16), (792772, 1273619776, 15), (923588, 1273404444, 7), (960651, 1273344530, 5), (1001716, 1273278701, 2), (1010654, 1273264449, 2),
  (1044935, 1273210037, 0)])]

theorem left39_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 379, nearZero⟩ .left 14 5 8 3 39 19 14 14 [(0, 13), (0, 14)] left39_0Hard left39_0Cuts 0
  2 = true := by decide +kernel

theorem left39_0Table : hardAll true 39 0 left39_0Hard = true := by decide +kernel

theorem left39_0Codes : codes true 39 0 left39_0Cuts = true := by decide +kernel

def left39_1Hard : List Nat := []

def left39_1Cuts : Marks := [([], [(1355182, 1272735014, 13), (1371155, 1272711374, 12), (1491207, 1272536151, 4), (1507022, 1272513386, 4)]),
  ([], [(1585255, 1272401830, 31), (1650376, 1272310297, 27), (1957819, 1271893721, 8), (2095111, 1271715585, 0)])]

theorem left39_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 379, nearZero⟩ .left 14 5 8 3 39 19 14 14 [(0, 14)] left39_1Hard left39_1Cuts 2 4 = true
  := by decide +kernel

theorem left39_1Table : hardAll true 39 0 left39_1Hard = true := by decide +kernel

theorem left39_1Codes : codes true 39 0 left39_1Cuts = true := by decide +kernel

def left39_2Hard : List Nat := []

def left39_2Cuts : Marks := [([], [(2167358, 1271623707, 27), (2193015, 1271591380, 26), (2423098, 1271308339, 12), (2487690, 1271231033, 8)]),
  ([], [(2637370, 1271055372, 31), (2641377, 1271050736, 30), (3013131, 1270634710, 8), (3131509, 1270507871, 0)])]

theorem left39_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 379, nearZero⟩ .left 14 5 8 3 39 19 14 14 [(0, 14)] left39_2Hard left39_2Cuts 4 6 = true
  := by decide +kernel

theorem left39_2Table : hardAll true 39 0 left39_2Hard = true := by decide +kernel

theorem left39_2Codes : codes true 39 0 left39_2Cuts = true := by decide +kernel

def left39_3Hard : List Nat := []

def left39_3Cuts : Marks := [([], [(3161140, 1270476530, 31), (3179798, 1270456876, 29), (3190457, 1270445677, 29), (3242158, 1270391649, 26), (3483380, 1270145784, 11),
  (3518375, 1270110944, 9)]),
  ([], [(3751169, 1269884286, 27), (3944334, 1269702709, 15), (4027580, 1269626200, 10), (4103691, 1269557140, 5), (4171816, 1269496036, 1)])]

theorem left39_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 379, nearZero⟩ .left 14 5 8 3 39 19 14 14 [(0, 14)] left39_3Hard left39_3Cuts 6 8 = true
  := by decide +kernel

theorem left39_3Table : hardAll true 39 0 left39_3Hard = true := by decide +kernel

theorem left39_3Codes : codes true 39 0 left39_3Cuts = true := by decide +kernel

def left39_4Hard : List Nat := []

def left39_4Cuts : Marks := [([], [(4217691, 1269455260, 30), (4255728, 1269421676, 28), (4354946, 1269335018, 22), (4543602, 1269173909, 10)]),
  ([], [(4753458, 1269000131, 29), (4787372, 1268972567, 27), (4824407, 1268942629, 25), (4949776, 1268842514, 17), (4999421, 1268803388, 14), (5047941,
  1268765428, 11), (5158530, 1268679925, 5), (5222622, 1268631007, 1)])]

theorem left39_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 379, nearZero⟩ .left 14 5 8 3 39 19 14 14 [(0, 14)] left39_4Hard left39_4Cuts 8 10 =
  true := by decide +kernel

theorem left39_4Table : hardAll true 39 0 left39_4Hard = true := by decide +kernel

theorem left39_4Codes : codes true 39 0 left39_4Cuts = true := by decide +kernel

def left39_5Hard : List Nat := [5569112, 6052648]

def left39_5Cuts : Marks := [([], [(5401325, 1268497013, 22), (5506201, 1268419981, 15), (5553834, 1268385377, 13), (5670125, 1268301881, 5), (5674612, 1268298687, 5), (5723004,
  1268264368, 2), (5748258, 1268246553, 1)]),
  ([], [(5810104, 1268203189, 29), (5949370, 1268106913, 20)])]

theorem left39_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 379, nearZero⟩ .left 14 5 8 3 39 19 14 14 [(0, 14)] left39_5Hard left39_5Cuts 10 12 =
  true := by decide +kernel

theorem left39_5Table : hardAll true 39 0 left39_5Hard = true := by decide +kernel

theorem left39_5Codes : codes true 39 0 left39_5Cuts = true := by decide +kernel

def left39_6Hard : List Nat := []

def left39_6Cuts : Marks := [([], [(6380071, 1267820657, 26), (6479110, 1267757178, 20), (6589562, 1267687374, 13), (6605967, 1267677094, 12)]),
  ([], [(7164151, 1267340236, 10)])]

theorem left39_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 379, nearZero⟩ .left 14 5 8 3 39 19 14 14 [(0, 14)] left39_6Hard left39_6Cuts 12 14 =
  true := by decide +kernel

theorem left39_6Table : hardAll true 39 0 left39_6Hard = true := by decide +kernel

theorem left39_6Codes : codes true 39 0 left39_6Cuts = true := by decide +kernel

def left39_7Hard : List Nat := []

def left39_7Cuts : Marks := [([], [(7692060, 1267043168, 10), (7728039, 1267023630, 8), (7819014, 1266974613, 2)]),
  ([(1, .cols .cell .cell)], [(7943395, 1266908482, 27), (8297947, 1266725385, 5), (8323895, 1266712289, 3)])]

theorem left39_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 379, nearZero⟩ .left 14 5 8 3 39 19 14 14 [(0, 13), (0, 14)] left39_7Hard left39_7Cuts
  14 16 = true := by decide +kernel

theorem left39_7Table : hardAll true 39 0 left39_7Hard = true := by decide +kernel

theorem left39_7Codes : codes true 39 0 left39_7Cuts = true := by decide +kernel

def left40_0Hard : List Nat := []

def left40_0Cuts : Marks := [([], [(19675, 1266640549, 30), (70378, 1266540222, 27), (108681, 1266465225, 25), (132150, 1266419607, 23), (214133, 1266262202, 18), (241881,
  1266209604, 17), (339538, 1266027149, 11)]),
  ([], [(552281, 1265643474, 30), (625215, 1265516110, 25), (737649, 1265323754, 18), (747439, 1265307228, 18)])]

theorem left40_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 378, nearZero⟩ .left 14 5 8 3 40 19 14 14 [(0, 14)] left40_0Hard left40_0Cuts 0 2 = true
  := by decide +kernel

theorem left40_0Table : hardAll true 40 0 left40_0Hard = true := by decide +kernel

theorem left40_0Codes : codes true 40 0 left40_0Cuts = true := by decide +kernel

def left40_1Hard : List Nat := []

def left40_1Cuts : Marks := [([], [(1077846, 1264769561, 30), (1094523, 1264743417, 29), (1109915, 1264719368, 28), (1121465, 1264701372, 27), (1270562, 1264472941, 18),
  (1424973, 1264243685, 9), (1529101, 1264093116, 2)]),
  ([], [(1573172, 1264030337, 31), (1574404, 1264028590, 31), (1692263, 1263863438, 24), (1766464, 1263761428, 20), (1819813, 1263689003, 16), (1886053,
  1263600122, 12), (1920034, 1263554971, 10), (1990696, 1263462025, 6), (2070588, 1263358452, 1)])]

theorem left40_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 378, nearZero⟩ .left 14 5 8 3 40 19 14 14 [(0, 14)] left40_1Hard left40_1Cuts 2 4 = true
  := by decide +kernel

theorem left40_1Table : hardAll true 40 0 left40_1Hard = true := by decide +kernel

theorem left40_1Codes : codes true 40 0 left40_1Cuts = true := by decide +kernel

def left40_2Hard : List Nat := []

def left40_2Cuts : Marks := [([], [(2137438, 1263272995, 29), (2230930, 1263155285, 23), (2278266, 1263096474, 20), (2310704, 1263056473, 18), (2346842, 1263012195, 16),
  (2350144, 1263008163, 16), (2360962, 1262994974, 15), (2435023, 1262905390, 11), (2440713, 1262898558, 11), (2449220, 1262888357, 10), (2555998,
  1262761664, 3), (2574174, 1262740344, 2), (2608779, 1262699948, 0), (2612472, 1262695652, 0)]),
  ([], [(2625586, 1262680421, 31), (2687606, 1262608872, 27), (2868263, 1262404954, 16), (3028935, 1262229016, 7), (3044185, 1262212575, 6)])]

theorem left40_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 378, nearZero⟩ .left 14 5 8 3 40 19 14 14 [(0, 14)] left40_2Hard left40_2Cuts 4 6 = true
  := by decide +kernel

theorem left40_2Table : hardAll true 40 0 left40_2Hard = true := by decide +kernel

theorem left40_2Codes : codes true 40 0 left40_2Cuts = true := by decide +kernel

def left40_3Hard : List Nat := []

def left40_3Cuts : Marks := [([], [(3167285, 1262081441, 30), (3213690, 1262032731, 27), (3400423, 1261840594, 16), (3440511, 1261800137, 14), (3553908, 1261687167, 7), (3574662,
  1261666723, 5)]),
  ([], [(3771692, 1261476113, 25), (3892194, 1261362550, 18), (3917316, 1261339155, 16), (3952094, 1261306925, 14)])]

theorem left40_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 378, nearZero⟩ .left 14 5 8 3 40 19 14 14 [(0, 14)] left40_3Hard left40_3Cuts 6 8 = true
  := by decide +kernel

theorem left40_3Table : hardAll true 40 0 left40_3Hard = true := by decide +kernel

theorem left40_3Codes : codes true 40 0 left40_3Cuts = true := by decide +kernel

def left40_4Hard : List Nat := []

def left40_4Cuts : Marks := [([], [(4252844, 1261035607, 28), (4337481, 1260961565, 23), (4392404, 1260914043, 19), (4400383, 1260907173, 19), (4485723, 1260834227, 14),
  (4625301, 1260716981, 5), (4653948, 1260693229, 3)]),
  ([], [(4845021, 1260537429, 24), (4901150, 1260492513, 20), (4922011, 1260475915, 19), (4980470, 1260429682, 16), (5115856, 1260324144, 7), (5175077,
  1260278643, 4), (5236715, 1260231704, 0)])]

theorem left40_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 378, nearZero⟩ .left 14 5 8 3 40 19 14 14 [(0, 14)] left40_4Hard left40_4Cuts 8 10 =
  true := by decide +kernel

theorem left40_4Table : hardAll true 40 0 left40_4Hard = true := by decide +kernel

theorem left40_4Codes : codes true 40 0 left40_4Cuts = true := by decide +kernel

def left40_5Hard : List Nat := []

def left40_5Cuts : Marks := [([], [(5443672, 1260077160, 19), (5630363, 1259941665, 8), (5706324, 1259887563, 3)]),
  ([], [(6288600, 1259491438, 0)])]

theorem left40_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 378, nearZero⟩ .left 14 5 8 3 40 19 14 14 [(0, 14)] left40_5Hard left40_5Cuts 10 12 =
  true := by decide +kernel

theorem left40_5Table : hardAll true 40 0 left40_5Hard = true := by decide +kernel

theorem left40_5Codes : codes true 40 0 left40_5Cuts = true := by decide +kernel

def left40_6Hard : List Nat := []

def left40_6Cuts : Marks := [([], [(6299885, 1259484070, 31), (6492321, 1259360166, 19), (6563288, 1259315277, 15), (6571241, 1259310273, 14), (6776692, 1259182823, 2)]),
  ([], [(6922402, 1259094505, 25), (7145451, 1258962521, 11), (7202868, 1258929158, 8), (7256228, 1258898371, 5), (7269582, 1258890698, 4), (7282027,
  1258883560, 3), (7312762, 1258865981, 1)])]

theorem left40_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 378, nearZero⟩ .left 14 5 8 3 40 19 14 14 [(0, 14)] left40_6Hard left40_6Cuts 12 14 =
  true := by decide +kernel

theorem left40_6Table : hardAll true 40 0 left40_6Hard = true := by decide +kernel

theorem left40_6Codes : codes true 40 0 left40_6Cuts = true := by decide +kernel

def left40_7Hard : List Nat := []

def left40_7Cuts : Marks := [([], [(7367903, 1258834612, 30), (7441499, 1258793087, 25), (7633235, 1258686693, 14), (7672594, 1258665166, 11)]),
  ([], [(8132244, 1258421370, 15), (8214862, 1258378981, 10), (8294297, 1258338621, 5)])]

theorem left40_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 378, nearZero⟩ .left 14 5 8 3 40 19 14 14 [(0, 14)] left40_7Hard left40_7Cuts 14 16 =
  true := by decide +kernel

theorem left40_7Table : hardAll true 40 0 left40_7Hard = true := by decide +kernel

theorem left40_7Codes : codes true 40 0 left40_7Cuts = true := by decide +kernel

def left41_0Hard : List Nat := []

def left41_0Cuts : Marks := [([], [(20054, 1258251187, 30), (33823, 1258223824, 29), (51630, 1258188571, 28), (201989, 1257896719, 19), (211849, 1257877937, 19), (232962,
  1257837864, 17), (366941, 1257588074, 9), (412580, 1257504720, 6)]),
  ([(8, .cols (.cols .cell .cell) .cell)], [(657765, 1257071322, 23), (727781, 1256951838, 19), (914781, 1256641533, 8), (917537, 1256637053, 7),
  (924330, 1256626023, 7), (1046618, 1256430159, 0)])]

theorem left41_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 377, nearZero⟩ .left 14 5 8 3 41 19 14 14 [(0, 12), (0, 13), (0, 14)] left41_0Hard
  left41_0Cuts 0 2 = true := by decide +kernel

theorem left41_0Table : hardAll true 41 0 left41_0Hard = true := by decide +kernel

theorem left41_0Codes : codes true 41 0 left41_0Cuts = true := by decide +kernel

def left41_1Hard : List Nat := []

def left41_1Cuts : Marks := [([], [(1049628, 1256425401, 31), (1073325, 1256388057, 30), (1077696, 1256381188, 30), (1096463, 1256351772, 29), (1110700, 1256329534, 28),
  (1126822, 1256304433, 27), (1497683, 1255749604, 4), (1556387, 1255665572, 1), (1563411, 1255655584, 0)]),
  ([], [(1604726, 1255597119, 30), (1625014, 1255568587, 28), (1656425, 1255524637, 26), (1656767, 1255524160, 26), (1679109, 1255493070, 25), (1691233,
  1255476256, 24), (1785940, 1255346291, 18), (1881730, 1255217280, 13), (2037899, 1255012031, 3)])]

theorem left41_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 377, nearZero⟩ .left 14 5 8 3 41 19 14 14 [(0, 14)] left41_1Hard left41_1Cuts 2 4 = true
  := by decide +kernel

theorem left41_1Table : hardAll true 41 0 left41_1Hard = true := by decide +kernel

theorem left41_1Codes : codes true 41 0 left41_1Cuts = true := by decide +kernel

def left41_2Hard : List Nat := []

def left41_2Cuts : Marks := [([], [(2110675, 1254918469, 31), (2131685, 1254891699, 29), (2158464, 1254857733, 28), (2163639, 1254851188, 27), (2183683, 1254825903, 26),
  (2241955, 1254752933, 23), (2402357, 1254556142, 13), (2458463, 1254488683, 9), (2504423, 1254433939, 7), (2611634, 1254308018, 0)]),
  ([], [(2633158, 1254283034, 31), (2665694, 1254245451, 29), (2754908, 1254143524, 23), (2777858, 1254117566, 22), (2787772, 1254106387, 21), (2802022,
  1254090351, 20), (3012697, 1253857964, 8)])]

theorem left41_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 377, nearZero⟩ .left 14 5 8 3 41 19 14 14 [(0, 14)] left41_2Hard left41_2Cuts 4 6 = true
  := by decide +kernel

theorem left41_2Table : hardAll true 41 0 left41_2Hard = true := by decide +kernel

theorem left41_2Codes : codes true 41 0 left41_2Cuts = true := by decide +kernel

def left41_3Hard : List Nat := []

def left41_3Cuts : Marks := [([], [(3255454, 1253600614, 25), (3356292, 1253496842, 19)]),
  ([], [(3879435, 1252985861, 19), (3880543, 1252984825, 19), (3958805, 1252912119, 14), (4113540, 1252771048, 4)])]

theorem left41_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 377, nearZero⟩ .left 14 5 8 3 41 19 14 14 [(0, 14)] left41_3Hard left41_3Cuts 6 8 = true
  := by decide +kernel

theorem left41_3Table : hardAll true 41 0 left41_3Hard = true := by decide +kernel

theorem left41_3Codes : codes true 41 0 left41_3Cuts = true := by decide +kernel

def left41_4Hard : List Nat := []

def left41_4Cuts : Marks := [([(3, .cols .cell .cell)], [(4276850, 1252625898, 26), (4524746, 1252412584, 11), (4537205, 1252402079, 11)]),
  ([], [(4810938, 1252176280, 26), (4885655, 1252116266, 21), (4945079, 1252069015, 18), (5214639, 1251859858, 1)])]

theorem left41_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 377, nearZero⟩ .left 14 5 8 3 41 19 14 14 [(0, 13), (0, 14)] left41_4Hard left41_4Cuts 8
  10 = true := by decide +kernel

theorem left41_4Table : hardAll true 41 0 left41_4Hard = true := by decide +kernel

theorem left41_4Codes : codes true 41 0 left41_4Cuts = true := by decide +kernel

def left41_5Hard : List Nat := []

def left41_5Cuts : Marks := [([], [(5275944, 1251813441, 29), (5500786, 1251646714, 16), (5557881, 1251605232, 12), (5587092, 1251584139, 10), (5764828, 1251457680, 0)]),
  ([], [(5843384, 1251402794, 27), (5845582, 1251401268, 27), (5918621, 1251350792, 22), (6092833, 1251232456, 12), (6143473, 1251198589, 9), (6152922,
  1251192296, 8), (6223756, 1251145381, 4), (6226539, 1251143546, 3), (6245228, 1251131248, 2), (6250615, 1251127710, 2), (6286810, 1251103998, 0)])]

theorem left41_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 377, nearZero⟩ .left 14 5 8 3 41 19 14 14 [(0, 14)] left41_5Hard left41_5Cuts 10 12 =
  true := by decide +kernel

theorem left41_5Table : hardAll true 41 0 left41_5Hard = true := by decide +kernel

theorem left41_5Codes : codes true 41 0 left41_5Cuts = true := by decide +kernel

def left41_6Hard : List Nat := []

def left41_6Cuts : Marks := [([], [(6473367, 1250983619, 20), (6720134, 1250828953, 5), (6805971, 1250776332, 0)]),
  ([], [(6961406, 1250682540, 23), (7099955, 1250600525, 14), (7242210, 1250517829, 5)])]

theorem left41_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 377, nearZero⟩ .left 14 5 8 3 41 19 14 14 [(0, 14)] left41_6Hard left41_6Cuts 12 14 =
  true := by decide +kernel

theorem left41_6Table : hardAll true 41 0 left41_6Hard = true := by decide +kernel

theorem left41_6Codes : codes true 41 0 left41_6Cuts = true := by decide +kernel

def left41_7Hard : List Nat := []

def left41_7Cuts : Marks := [([], [(7349271, 1250456578, 31), (7402525, 1250426420, 28), (7601538, 1250315496, 16), (7612073, 1250309702, 15), (7675517, 1250274963, 11),
  (7768428, 1250224584, 5), (7805076, 1250204870, 3)]),
  ([], [(7880069, 1250164809, 31), (8108959, 1250044786, 17), (8189750, 1250003212, 12), (8275457, 1249959550, 6)])]

theorem left41_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 377, nearZero⟩ .left 14 5 8 3 41 19 14 14 [(0, 14)] left41_7Hard left41_7Cuts 14 16 =
  true := by decide +kernel

theorem left41_7Table : hardAll true 41 0 left41_7Hard = true := by decide +kernel

theorem left41_7Codes : codes true 41 0 left41_7Cuts = true := by decide +kernel

def left42_0Hard : List Nat := [357818]

def left42_0Cuts : Marks := [([], [(167521, 1249574108, 21), (177290, 1249555349, 21), (231939, 1249451193, 17), (248901, 1249419132, 16), (263900, 1249390888, 15), (270196,
  1249379060, 15), (328906, 1249269596, 11), (346006, 1249237990, 10), (361339, 1249209756, 9), (386169, 1249164242, 8), (404212, 1249131330, 7),
  (410786, 1249119371, 6), (437340, 1249071251, 5), (515502, 1248931276, 0)]),
  ([], [(666590, 1248667551, 23), (758681, 1248511078, 17), (879934, 1248309799, 10), (904693, 1248269346, 8)])]

theorem left42_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 376, nearZero⟩ .left 14 5 8 3 42 19 14 14 [(0, 14)] left42_0Hard left42_0Cuts 0 2 = true
  := by decide +kernel

theorem left42_0Table : hardAll true 42 0 left42_0Hard = true := by decide +kernel

theorem left42_0Codes : codes true 42 0 left42_0Cuts = true := by decide +kernel

def left42_1Hard : List Nat := []

def left42_1Cuts : Marks := [([], [(1083391, 1247983641, 29), (1096181, 1247963604, 29), (1121773, 1247923676, 27), (1192729, 1247814085, 23), (1193275, 1247813248, 23),
  (1317555, 1247625180, 15), (1325282, 1247613647, 15), (1381703, 1247529981, 11), (1382517, 1247528781, 11)]),
  ([], [(1651928, 1247142303, 27), (1765911, 1246984965, 20), (1780036, 1246965713, 19), (1783208, 1246961397, 19), (1791506, 1246950120, 18), (1796232,
  1246943704, 18), (1988864, 1246687202, 6)])]

theorem left42_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 376, nearZero⟩ .left 14 5 8 3 42 19 14 14 [(0, 14)] left42_1Hard left42_1Cuts 2 4 = true
  := by decide +kernel

theorem left42_1Table : hardAll true 42 0 left42_1Hard = true := by decide +kernel

theorem left42_1Codes : codes true 42 0 left42_1Cuts = true := by decide +kernel

end AsIf.Digamma
