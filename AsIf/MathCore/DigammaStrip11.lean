import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades left46, left47, left48, left49, left50. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def left46_5Hard : List Nat := []

def left46_5Cuts : Marks := [([], [(5244964, 1209893770, 31), (5268903, 1209875676, 30), (5500164, 1209704091, 16), (5622982, 1209615269, 8), (5628962, 1209610985, 8)]),
  ([], [(5828879, 1209469808, 28), (6048311, 1209319350, 14), (6077912, 1209299404, 13), (6101211, 1209283761, 11), (6139450, 1209258195, 9), (6157132,
  1209246419, 8), (6188901, 1209225333, 6)])]

theorem left46_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 372, nearZero⟩ .left 14 5 8 3 46 19 14 14 [(0, 14)] left46_5Hard left46_5Cuts 10 12 =
  true := by decide +kernel

theorem left46_5Table : hardAll true 46 0 left46_5Hard = true := by decide +kernel

theorem left46_5Codes : codes true 46 0 left46_5Cuts = true := by decide +kernel

def left46_6Hard : List Nat := []

def left46_6Cuts : Marks := [([], [(6388681, 1209094811, 26), (6588807, 1208967555, 13), (6649403, 1208929691, 10), (6703257, 1208896295, 6), (6803903, 1208834516, 0)]),
  ([], [(6851811, 1208805397, 29), (6934866, 1208755344, 24), (7028678, 1208699458, 19), (7165996, 1208618871, 10), (7229390, 1208582145, 6), (7237240,
  1208577618, 6)])]

theorem left46_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 372, nearZero⟩ .left 14 5 8 3 46 19 14 14 [(0, 14)] left46_6Hard left46_6Cuts 12 14 =
  true := by decide +kernel

theorem left46_6Table : hardAll true 46 0 left46_6Hard = true := by decide +kernel

theorem left46_6Codes : codes true 46 0 left46_6Cuts = true := by decide +kernel

def left46_7Hard : List Nat := []

def left46_7Cuts : Marks := [([], [(7476310, 1208441895, 23), (7764764, 1208283483, 6)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], [(8095833, 1208108503, 17), (8105657, 1208103417, 17), (8130056, 1208090815, 15)])]

theorem left46_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 372, nearZero⟩ .left 14 5 8 3 46 19 14 14 [(0, 11), (0, 12), (0, 13), (0, 14)]
  left46_7Hard left46_7Cuts 14 16 = true := by decide +kernel

theorem left46_7Table : hardAll true 46 0 left46_7Hard = true := by decide +kernel

theorem left46_7Codes : codes true 46 0 left46_7Cuts = true := by decide +kernel

def left47_0Hard : List Nat := []

def left47_0Cuts : Marks := [([], [(138442, 1207687090, 23), (159082, 1207647236, 22), (168621, 1207628881, 21), (230537, 1207510737, 17), (264935, 1207445831, 15), (392656,
  1207209282, 8), (400885, 1207194276, 7), (480284, 1207050929, 2), (488859, 1207035600, 2), (491987, 1207030016, 1)]),
  ([], [(596932, 1206844925, 27), (654879, 1206744565, 24), (707657, 1206654270, 20), (763315, 1206560176, 17), (963964, 1206230261, 5)])]

theorem left47_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 371, nearZero⟩ .left 14 5 8 3 47 19 14 14 [(0, 14)] left47_0Hard left47_0Cuts 0 2 = true
  := by decide +kernel

theorem left47_0Table : hardAll true 47 0 left47_0Hard = true := by decide +kernel

theorem left47_0Codes : codes true 47 0 left47_0Cuts = true := by decide +kernel

def left47_1Hard : List Nat := []

def left47_1Cuts : Marks := [([], [(1109743, 1205999306, 28), (1130181, 1205967493, 27), (1231859, 1205811229, 20), (1234433, 1205807315, 20), (1320882, 1205677101, 15),
  (1383020, 1205584927, 11), (1386829, 1205579315, 11), (1405098, 1205552459, 10), (1405449, 1205551945, 10), (1485019, 1205436141, 5), (1529091,
  1205372800, 2)]),
  ([(21, .cols .cell .cell)], [(1614637, 1205251446, 29), (1638056, 1205218584, 28), (1767596, 1205039555, 20), (1820126, 1204968251, 16), (1827561,
  1204958217, 16), (1836170, 1204946619, 15), (1903241, 1204856917, 11), (2053017, 1204660766, 2), (2068310, 1204641055, 1)])]

theorem left47_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 371, nearZero⟩ .left 14 5 8 3 47 19 14 14 [(0, 13), (0, 14)] left47_1Hard left47_1Cuts 2
  4 = true := by decide +kernel

theorem left47_1Table : hardAll true 47 0 left47_1Hard = true := by decide +kernel

theorem left47_1Codes : codes true 47 0 left47_1Cuts = true := by decide +kernel

def left47_2Hard : List Nat := []

def left47_2Cuts : Marks := [([], [(2147806, 1204539509, 28), (2156773, 1204528152, 28), (2248805, 1204412686, 22), (2322339, 1204321856, 18), (2497056, 1204110963, 7), (2544067,
  1204055369, 4)]),
  ([], [(2627172, 1203958251, 31), (2773215, 1203791088, 22), (2969453, 1203573240, 10), (2988851, 1203552115, 9), (3062309, 1203472762, 5)])]

theorem left47_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 371, nearZero⟩ .left 14 5 8 3 47 19 14 14 [(0, 14)] left47_2Hard left47_2Cuts 4 6 = true
  := by decide +kernel

theorem left47_2Table : hardAll true 47 0 left47_2Hard = true := by decide +kernel

theorem left47_2Codes : codes true 47 0 left47_2Cuts = true := by decide +kernel

def left47_3Hard : List Nat := []

def left47_3Cuts : Marks := [([], [(3162112, 1203366566, 30), (3192262, 1203334845, 29), (3263944, 1203260087, 24), (3302623, 1203220130, 22), (3330409, 1203191588, 20),
  (3346227, 1203175400, 19), (3365343, 1203155894, 18), (3414286, 1203106243, 15), (3521358, 1202999046, 9), (3574440, 1202946613, 5)]),
  ([], [(3673826, 1202849682, 31), (3679429, 1202844265, 31), (3837495, 1202693493, 21), (3888231, 1202645920, 18), (3920171, 1202616173, 16), (3954163,
  1202584685, 14), (3974635, 1202565803, 13)])]

theorem left47_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 371, nearZero⟩ .left 14 5 8 3 47 19 14 14 [(0, 14)] left47_3Hard left47_3Cuts 6 8 = true
  := by decide +kernel

theorem left47_3Table : hardAll true 47 0 left47_3Hard = true := by decide +kernel

theorem left47_3Codes : codes true 47 0 left47_3Cuts = true := by decide +kernel

def left47_4Hard : List Nat := []

def left47_4Cuts : Marks := [([(1, .cols .cell .cell)], [(4282585, 1202289148, 26), (4305056, 1202269486, 25), (4549529, 1202059986, 10), (4598911, 1202018627, 7), (4610188,
  1202009226, 6), (4632737, 1201990476, 5), (4633337, 1201989978, 5)]),
  ([], [(4729234, 1201910970, 31), (4739711, 1201902407, 30), (4765474, 1201881412, 29), (4828310, 1201830546, 25), (5087987, 1201625366, 9), (5115244,
  1201604287, 7), (5161233, 1201568915, 4), (5209629, 1201531948, 2)])]

theorem left47_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 371, nearZero⟩ .left 14 5 8 3 47 19 14 14 [(0, 13), (0, 14)] left47_4Hard left47_4Cuts 8
  10 = true := by decide +kernel

theorem left47_4Table : hardAll true 47 0 left47_4Hard = true := by decide +kernel

theorem left47_4Codes : codes true 47 0 left47_4Cuts = true := by decide +kernel

def left47_5Hard : List Nat := []

def left47_5Cuts : Marks := [([], [(5247499, 1201503205, 31), (5337783, 1201435321, 26), (5341266, 1201432719, 25), (5364542, 1201415371, 24), (5558994, 1201272706, 12),
  (5662330, 1201198497, 6)]),
  ([], [(5866550, 1201055003, 25), (5883177, 1201043501, 24), (6020964, 1200949207, 16), (6122996, 1200880534, 10), (6136967, 1200871207, 9), (6279403,
  1200777120, 0), (6282273, 1200775244, 0)])]

theorem left47_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 371, nearZero⟩ .left 14 5 8 3 47 19 14 14 [(0, 14)] left47_5Hard left47_5Cuts 10 12 =
  true := by decide +kernel

theorem left47_5Table : hardAll true 47 0 left47_5Hard = true := by decide +kernel

theorem left47_5Codes : codes true 47 0 left47_5Cuts = true := by decide +kernel

def left47_6Hard : List Nat := []

def left47_6Cuts : Marks := [([], [(6551312, 1200602492, 16), (6727320, 1200492805, 5), (6799932, 1200448294, 0)]),
  ([], [(6834566, 1200427212, 30), (7167626, 1200229278, 10)])]

theorem left47_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 371, nearZero⟩ .left 14 5 8 3 47 19 14 14 [(0, 14)] left47_6Hard left47_6Cuts 12 14 =
  true := by decide +kernel

theorem left47_6Table : hardAll true 47 0 left47_6Hard = true := by decide +kernel

theorem left47_6Codes : codes true 47 0 left47_6Cuts = true := by decide +kernel

def left47_7Hard : List Nat := []

def left47_7Cuts : Marks := [([(30, .cols .cell .cell)], [(7481015, 1200050620, 23), (7481083, 1200050581, 23), (7536474, 1200019736, 20), (7571544, 1200000316, 17), (7699432,
  1199930220, 10), (7825892, 1199861993, 2), (7844542, 1199852021, 1)]),
  ([(1, .cols .cell .cell)], [])]

theorem left47_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 371, nearZero⟩ .left 14 5 8 3 47 19 14 14 [(0, 13), (0, 14)] left47_7Hard left47_7Cuts
  14 16 = true := by decide +kernel

theorem left47_7Table : hardAll true 47 0 left47_7Hard = true := by decide +kernel

theorem left47_7Codes : codes true 47 0 left47_7Cuts = true := by decide +kernel

def left48_0Hard : List Nat := []

def left48_0Cuts : Marks := [([], [(109820, 1199353994, 25), (120436, 1199333334, 24), (165360, 1199246470, 21), (299266, 1198992881, 13), (321206, 1198952075, 12), (344260,
  1198909419, 10), (412567, 1198784342, 6), (461713, 1198695544, 3), (483486, 1198656520, 2), (523299, 1198585653, 0)]),
  ([], [(570230, 1198502927, 29), (755936, 1198183904, 17), (806448, 1198099358, 14), (847680, 1198031032, 12), (1030604, 1197735116, 1)])]

theorem left48_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 370, nearZero⟩ .left 14 5 8 3 48 19 14 14 [(0, 14)] left48_0Hard left48_0Cuts 0 2 = true
  := by decide +kernel

theorem left48_0Table : hardAll true 48 0 left48_0Hard = true := by decide +kernel

theorem left48_0Codes : codes true 48 0 left48_0Cuts = true := by decide +kernel

def left48_1Hard : List Nat := []

def left48_1Cuts : Marks := [([], [(1207276, 1197460024, 22), (1254786, 1197387766, 19), (1271502, 1197362513, 18), (1274843, 1197357475, 18), (1365322, 1197222378, 12),
  (1392506, 1197182277, 11), (1396800, 1197175963, 10), (1424758, 1197134989, 9), (1470422, 1197068563, 6), (1546231, 1196959637, 1), (1548515,
  1196956380, 1)]),
  ([], [(1633632, 1196836099, 28), (1728000, 1196705110, 22), (1749927, 1196675023, 21), (1811085, 1196591789, 17), (1818475, 1196581798, 17), (2005548,
  1196333639, 5), (2029589, 1196302394, 4), (2069328, 1196251062, 1)])]

theorem left48_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 370, nearZero⟩ .left 14 5 8 3 48 19 14 14 [(0, 14)] left48_1Hard left48_1Cuts 2 4 = true
  := by decide +kernel

theorem left48_1Table : hardAll true 48 0 left48_1Hard = true := by decide +kernel

theorem left48_1Codes : codes true 48 0 left48_1Cuts = true := by decide +kernel

def left48_2Hard : List Nat := []

def left48_2Cuts : Marks := [([], [(2403942, 1195833825, 13), (2413149, 1195822709, 12), (2424759, 1195808720, 12), (2458980, 1195767661, 9), (2473888, 1195749855, 9), (2492566,
  1195727615, 7), (2525113, 1195689044, 5)]),
  ([], [(2697623, 1195488381, 27), (2716810, 1195466447, 26)])]

theorem left48_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 370, nearZero⟩ .left 14 5 8 3 48 19 14 14 [(0, 14)] left48_2Hard left48_2Cuts 4 6 = true
  := by decide +kernel

theorem left48_2Table : hardAll true 48 0 left48_2Hard = true := by decide +kernel

theorem left48_2Codes : codes true 48 0 left48_2Cuts = true := by decide +kernel

def left48_3Hard : List Nat := []

def left48_3Cuts : Marks := [([], [(3268491, 1194866695, 24), (3307278, 1194826656, 22), (3362915, 1194769686, 18), (3379800, 1194752504, 17), (3399777, 1194732237, 16),
  (3561295, 1194570872, 6), (3598538, 1194534280, 4), (3635568, 1194498124, 2)]),
  ([], [(3705458, 1194430484, 29), (3718186, 1194418251, 29), (3751091, 1194386742, 27), (3839778, 1194302661, 21), (3839795, 1194302646, 21), (3972636,
  1194178963, 13), (3981841, 1194170491, 12), (4036906, 1194120072, 9), (4150602, 1194017372, 2), (4181927, 1193989404, 0)])]

theorem left48_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 370, nearZero⟩ .left 14 5 8 3 48 19 14 14 [(0, 14)] left48_3Hard left48_3Cuts 6 8 = true
  := by decide +kernel

theorem left48_3Table : hardAll true 48 0 left48_3Hard = true := by decide +kernel

theorem left48_3Codes : codes true 48 0 left48_3Cuts = true := by decide +kernel

def left48_4Hard : List Nat := []

def left48_4Cuts : Marks := [([], [(4351901, 1193840037, 22), (4526908, 1193690356, 11), (4546202, 1193674103, 10), (4557808, 1193664349, 9), (4600865, 1193628314, 7), (4625101,
  1193608137, 5), (4696914, 1193548787, 1), (4705234, 1193541952, 0)]),
  ([], [(4730759, 1193521041, 31), (4758007, 1193498807, 29), (4912034, 1193374836, 20), (4936018, 1193355790, 18), (4992053, 1193311557, 15), (5132134,
  1193202586, 6), (5160757, 1193180597, 5)])]

theorem left48_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 370, nearZero⟩ .left 14 5 8 3 48 19 14 14 [(0, 14)] left48_4Hard left48_4Cuts 8 10 =
  true := by decide +kernel

theorem left48_4Table : hardAll true 48 0 left48_4Hard = true := by decide +kernel

theorem left48_4Codes : codes true 48 0 left48_4Cuts = true := by decide +kernel

def left48_5Hard : List Nat := []

def left48_5Cuts : Marks := [([], [(5314260, 1193064239, 27), (5325658, 1193055703, 26), (5334975, 1193048737, 26), (5365483, 1193025989, 24), (5671217, 1192803484, 5), (5728858,
  1192762613, 2), (5745080, 1192751172, 1)]),
  ([], [(5824266, 1192695694, 28), (6019635, 1192561425, 16), (6143286, 1192478311, 9), (6258843, 1192401907, 1)])]

theorem left48_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 370, nearZero⟩ .left 14 5 8 3 48 19 14 14 [(0, 14)] left48_5Hard left48_5Cuts 10 12 =
  true := by decide +kernel

theorem left48_5Table : hardAll true 48 0 left48_5Hard = true := by decide +kernel

theorem left48_5Codes : codes true 48 0 left48_5Cuts = true := by decide +kernel

def left48_6Hard : List Nat := []

def left48_6Cuts : Marks := [([], [(6322167, 1192360547, 30), (6351802, 1192341312, 28), (6515098, 1192236701, 18), (6553325, 1192212542, 16), (6694625, 1192124304, 7), (6718002,
  1192109866, 5), (6787146, 1192067418, 1)]),
  ([], [(6844159, 1192032709, 30), (7120434, 1191868125, 13), (7197634, 1191823177, 8), (7285484, 1191772568, 3), (7286940, 1191771735, 3)])]

theorem left48_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 370, nearZero⟩ .left 14 5 8 3 48 19 14 14 [(0, 14)] left48_6Hard left48_6Cuts 12 14 =
  true := by decide +kernel

theorem left48_6Table : hardAll true 48 0 left48_6Hard = true := by decide +kernel

theorem left48_6Codes : codes true 48 0 left48_6Cuts = true := by decide +kernel

def left48_7Hard : List Nat := []

def left48_7Cuts : Marks := [([], [(7537341, 1191630573, 19), (7688938, 1191547248, 10), (7736852, 1191521238, 7)]),
  ([(1, .cols .cell (.cols .cell .cell))], [(8308062, 1191222656, 4)])]

theorem left48_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 370, nearZero⟩ .left 14 5 8 3 48 19 14 14 [(0, 12), (0, 13), (0, 14)] left48_7Hard
  left48_7Cuts 14 16 = true := by decide +kernel

theorem left48_7Table : hardAll true 48 0 left48_7Hard = true := by decide +kernel

theorem left48_7Codes : codes true 48 0 left48_7Cuts = true := by decide +kernel

def left49_0Hard : List Nat := []

def left49_0Cuts : Marks := [([(31, .cell)], [(114620, 1190955891, 25), (247491, 1190701244, 16), (329063, 1190548757, 11), (356382, 1190498323, 10), (410354, 1190399607, 6),
  (429774, 1190364383, 5), (437362, 1190350662, 5), (482796, 1190268997, 2), (511052, 1190218630, 0)]),
  ([], [(624961, 1190018783, 25), (627232, 1190014849, 25), (664338, 1189950867, 23), (690021, 1189906889, 21), (894647, 1189565184, 9)])]

theorem left49_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 369, nearZero⟩ .left 14 5 8 3 49 19 14 14 [(0, 14)] left49_0Hard left49_0Cuts 0 2 = true
  := by decide +kernel

theorem left49_0Table : hardAll true 49 0 left49_0Hard = true := by decide +kernel

theorem left49_0Codes : codes true 49 0 left49_0Cuts = true := by decide +kernel

def left49_1Hard : List Nat := []

def left49_1Cuts : Marks := [([], [(1228423, 1189039017, 21), (1261937, 1188988197, 18), (1275443, 1188967815, 18), (1480925, 1188664617, 5)]),
  ([], [(1582814, 1188518909, 31), (1585047, 1188515749, 31), (1607102, 1188484613, 29), (1629366, 1188453322, 28), (1643973, 1188432869, 27), (1776658,
  1188249764, 19), (1833516, 1188172754, 16), (1885993, 1188102436, 12), (1954857, 1188011241, 8), (1997192, 1187955777, 6), (2053761, 1187882369,
  2)])]

theorem left49_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 369, nearZero⟩ .left 14 5 8 3 49 19 14 14 [(0, 14)] left49_1Hard left49_1Cuts 2 4 = true
  := by decide +kernel

theorem left49_1Table : hardAll true 49 0 left49_1Hard = true := by decide +kernel

theorem left49_1Codes : codes true 49 0 left49_1Cuts = true := by decide +kernel

def left49_2Hard : List Nat := []

def left49_2Cuts : Marks := [([], [(2184523, 1187715686, 26), (2196968, 1187700037, 25), (2259685, 1187621730, 22), (2287429, 1187587383, 20), (2363052, 1187494662, 15),
  (2393135, 1187458139, 13), (2400564, 1187449152, 13), (2442389, 1187398779, 10), (2555438, 1187264556, 4), (2598172, 1187214536, 1), (2598974,
  1187213602, 1)]),
  ([], [(2689157, 1187109326, 27), (2898323, 1186873891, 15), (2921650, 1186848174, 13), (2930033, 1186838957, 13), (3022057, 1186738680, 7), (3091525,
  1186664045, 3)])]

theorem left49_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 369, nearZero⟩ .left 14 5 8 3 49 19 14 14 [(0, 14)] left49_2Hard left49_2Cuts 4 6 = true
  := by decide +kernel

theorem left49_2Table : hardAll true 49 0 left49_2Hard = true := by decide +kernel

theorem left49_2Codes : codes true 49 0 left49_2Cuts = true := by decide +kernel

def left49_3Hard : List Nat := []

def left49_3Cuts : Marks := [([], [(3283033, 1186462897, 23), (3371303, 1186372389, 18), (3403743, 1186339467, 16), (3486939, 1186255856, 11), (3598382, 1186145677, 4)]),
  ([], [(3754465, 1185994764, 26), (3768965, 1185980941, 25), (3792502, 1185958574, 24), (3811766, 1185940331, 23), (3900303, 1185857221, 17), (3980542,
  1185782930, 13), (4065304, 1185705489, 7), (4119035, 1185656943, 4), (4126329, 1185650386, 4)])]

theorem left49_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 369, nearZero⟩ .left 14 5 8 3 49 19 14 14 [(0, 14)] left49_3Hard left49_3Cuts 6 8 = true
  := by decide +kernel

theorem left49_3Table : hardAll true 49 0 left49_3Hard = true := by decide +kernel

theorem left49_3Codes : codes true 49 0 left49_3Cuts = true := by decide +kernel

def left49_4Hard : List Nat := []

def left49_4Cuts : Marks := [([], [(4268992, 1185523637, 27), (4513906, 1185312582, 12), (4660794, 1185189801, 3)]),
  ([], [(4841085, 1185042825, 24), (5000944, 1184915817, 14), (5047407, 1184879470, 11), (5147392, 1184802098, 5), (5156832, 1184794852, 5)])]

theorem left49_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 369, nearZero⟩ .left 14 5 8 3 49 19 14 14 [(0, 14)] left49_4Hard left49_4Cuts 8 10 =
  true := by decide +kernel

theorem left49_4Table : hardAll true 49 0 left49_4Hard = true := by decide +kernel

theorem left49_4Codes : codes true 49 0 left49_4Cuts = true := by decide +kernel

def left49_5Hard : List Nat := []

def left49_5Cuts : Marks := [([], [(5284465, 1184697864, 29), (5438372, 1184583293, 20), (5475970, 1184555691, 17), (5485011, 1184549077, 17), (5618810, 1184452179, 9), (5720170,
  1184379996, 2)]),
  ([], [(5826210, 1184305584, 28)])]

theorem left49_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 369, nearZero⟩ .left 14 5 8 3 49 19 14 14 [(0, 14)] left49_5Hard left49_5Cuts 10 12 =
  true := by decide +kernel

theorem left49_5Table : hardAll true 49 0 left49_5Hard = true := by decide +kernel

theorem left49_5Codes : codes true 49 0 left49_5Cuts = true := by decide +kernel

def left49_6Hard : List Nat := [6674188]

def left49_6Cuts : Marks := [([], [(6401955, 1183920181, 25), (6462122, 1183881631, 21), (6585254, 1183803701, 14), (6641279, 1183768666, 10)]),
  ([], [(6903596, 1183608042, 26), (7062095, 1183513633, 16), (7183760, 1183442467, 9), (7192487, 1183437405, 9)])]

theorem left49_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 369, nearZero⟩ .left 14 5 8 3 49 19 14 14 [(0, 14)] left49_6Hard left49_6Cuts 12 14 =
  true := by decide +kernel

theorem left49_6Table : hardAll true 49 0 left49_6Hard = true := by decide +kernel

theorem left49_6Codes : codes true 49 0 left49_6Cuts = true := by decide +kernel

def left49_7Hard : List Nat := []

def left49_7Cuts : Marks := [([], [(7512041, 1183255877, 21), (7675133, 1183166014, 11), (7821093, 1183087124, 2)]),
  ([], [(8030462, 1182976412, 21), (8149392, 1182914771, 14), (8192552, 1182892619, 11), (8384175, 1182795650, 0)])]

theorem left49_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 369, nearZero⟩ .left 14 5 8 3 49 19 14 14 [(0, 14)] left49_7Hard left49_7Cuts 14 16 =
  true := by decide +kernel

theorem left49_7Table : hardAll true 49 0 left49_7Hard = true := by decide +kernel

theorem left49_7Codes : codes true 49 0 left49_7Cuts = true := by decide +kernel

def left50_0Hard : List Nat := []

def left50_0Cuts : Marks := [([], [(6693, 1182779762, 31), (92844, 1182609481, 26), (123257, 1182550193, 24), (199761, 1182402908, 19), (202043, 1182398555, 19), (216466,
  1182371095, 18), (273850, 1182262751, 15), (414161, 1182003787, 6), (442761, 1181952010, 4), (500219, 1181848998, 1), (512125, 1181827820, 0)]),
  ([], [(525057, 1181804879, 31), (544220, 1181771008, 30), (549202, 1181762226, 30), (602538, 1181668819, 27), (637927, 1181607451, 25), (660980,
  1181567732, 23), (691393, 1181515643, 21), (698298, 1181503864, 21), (712568, 1181479581, 20), (776226, 1181372172, 16), (833089, 1181277482, 13),
  (955597, 1181077394, 5), (977310, 1181042476, 4), (990995, 1181020553, 3), (1017927, 1180977593, 1), (1018264, 1180977057, 1), (1046766, 1180931863,
  0)])]

theorem left50_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 368, nearZero⟩ .left 14 5 8 3 50 19 14 14 [(0, 14)] left50_0Hard left50_0Cuts 0 2 = true
  := by decide +kernel

theorem left50_0Table : hardAll true 50 0 left50_0Hard = true := by decide +kernel

theorem left50_0Codes : codes true 50 0 left50_0Cuts = true := by decide +kernel

def left50_1Hard : List Nat := []

def left50_1Cuts : Marks := [([], [(1082057, 1180876280, 29), (1128820, 1180803265, 27), (1146475, 1180775886, 26), (1210232, 1180677848, 22), (1437562, 1180338642, 8), (1536716,
  1180195557, 2)]),
  ([], [(1750652, 1179896370, 21), (1753354, 1179892673, 20), (1815766, 1179807800, 17), (1893792, 1179703143, 12), (1906033, 1179686868, 11), (1927819,
  1179657998, 10), (1993491, 1179571704, 6)])]

theorem left50_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 368, nearZero⟩ .left 14 5 8 3 50 19 14 14 [(0, 14)] left50_1Hard left50_1Cuts 2 4 = true
  := by decide +kernel

theorem left50_1Table : hardAll true 50 0 left50_1Hard = true := by decide +kernel

theorem left50_1Codes : codes true 50 0 left50_1Cuts = true := by decide +kernel

def left50_2Hard : List Nat := []

def left50_2Cuts : Marks := [([], [(2122580, 1179405225, 30), (2227300, 1179273146, 24), (2266491, 1179224384, 21), (2267209, 1179223495, 21), (2527587, 1178908461, 5), (2531862,
  1178903414, 5)]),
  ([], [(2733126, 1178670196, 25), (2774332, 1178623485, 22), (2794389, 1178600874, 21), (2849895, 1178538717, 18), (2899751, 1178483410, 15), (2979856,
  1178395560, 10), (2981038, 1178394274, 10), (3034542, 1178336295, 6), (3127287, 1178237071, 1)])]

theorem left50_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 368, nearZero⟩ .left 14 5 8 3 50 19 14 14 [(0, 14)] left50_2Hard left50_2Cuts 4 6 = true
  := by decide +kernel

theorem left50_2Table : hardAll true 50 0 left50_2Hard = true := by decide +kernel

theorem left50_2Codes : codes true 50 0 left50_2Cuts = true := by decide +kernel

def left50_3Hard : List Nat := []

def left50_3Cuts : Marks := [([(6, .cols .cell .cell)], [(3305332, 1178050999, 22), (3342232, 1178013143, 20), (3463622, 1177890267, 12), (3508171, 1177845802, 9), (3550322,
  1177804037, 7), (3566632, 1177787954, 6), (3578647, 1177776135, 5), (3583063, 1177771797, 5), (3584167, 1177770713, 5), (3619610, 1177736019, 3)]),
  ([], [(3677348, 1177679935, 31), (3802367, 1177560321, 23), (3855249, 1177510460, 20), (3858147, 1177507740, 20), (3944400, 1177427369, 15), (3948266,
  1177423794, 15), (4078553, 1177304577, 7), (4106780, 1177279076, 5), (4127360, 1177260556, 4)])]

theorem left50_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 368, nearZero⟩ .left 14 5 8 3 50 19 14 14 [(0, 13), (0, 14)] left50_3Hard left50_3Cuts 6
  8 = true := by decide +kernel

theorem left50_3Table : hardAll true 50 0 left50_3Hard = true := by decide +kernel

theorem left50_3Codes : codes true 50 0 left50_3Cuts = true := by decide +kernel

def left50_4Hard : List Nat := []

def left50_4Cuts : Marks := [([(18, .cols .cell .cell)], [(4228130, 1177170745, 29), (4430581, 1176994578, 17), (4433794, 1176991828, 17), (4434849, 1176990924, 17), (4463746,
  1176966249, 15), (4474586, 1176957021, 14), (4530635, 1176909554, 11), (4630242, 1176826207, 5)]),
  ([], [(4762236, 1176717705, 29), (4871822, 1176629264, 22), (4891339, 1176613666, 21), (4900784, 1176606134, 20), (5031033, 1176503347, 12), (5048036,
  1176490075, 11)])]

theorem left50_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 368, nearZero⟩ .left 14 5 8 3 50 19 14 14 [(0, 13), (0, 14)] left50_4Hard left50_4Cuts 8
  10 = true := by decide +kernel

theorem left50_4Table : hardAll true 50 0 left50_4Hard = true := by decide +kernel

theorem left50_4Codes : codes true 50 0 left50_4Cuts = true := by decide +kernel

def left50_5Hard : List Nat := []

def left50_5Cuts : Marks := [([], [(5389801, 1176230271, 23), (5392579, 1176228212, 22), (5740726, 1175976580, 1)]),
  ([], [(6048743, 1175764073, 14), (6131477, 1175708529, 9), (6137938, 1175704218, 9), (6176709, 1175678429, 7), (6285803, 1175606594, 0)])]

theorem left50_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 368, nearZero⟩ .left 14 5 8 3 50 19 14 14 [(0, 14)] left50_5Hard left50_5Cuts 10 12 =
  true := by decide +kernel

theorem left50_5Table : hardAll true 50 0 left50_5Hard = true := by decide +kernel

theorem left50_5Codes : codes true 50 0 left50_5Cuts = true := by decide +kernel

def left50_6Hard : List Nat := []

def left50_6Cuts : Marks := [([], [(6323781, 1175581837, 30), (6396396, 1175534856, 25), (6448816, 1175501226, 22), (6477158, 1175483141, 20), (6616568, 1175395183, 12),
  (6722869, 1175329205, 5), (6735248, 1175321582, 4)]),
  ([], [(6956246, 1175187561, 23), (7013617, 1175153398, 19), (7143792, 1175076819, 11), (7238657, 1175021815, 6), (7286473, 1174994343, 3)])]

theorem left50_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 368, nearZero⟩ .left 14 5 8 3 50 19 14 14 [(0, 14)] left50_6Hard left50_6Cuts 12 14 =
  true := by decide +kernel

theorem left50_6Table : hardAll true 50 0 left50_6Hard = true := by decide +kernel

theorem left50_6Codes : codes true 50 0 left50_6Cuts = true := by decide +kernel

end AsIf.Digamma
