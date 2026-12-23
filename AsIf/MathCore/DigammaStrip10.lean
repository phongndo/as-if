import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades left42, left43, left44, left45, left46. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def left42_2Hard : List Nat := []

def left42_2Cuts : Marks := [([], [(2391666, 1246180468, 14), (2422696, 1246142998, 12), (2476379, 1246078678, 8), (2499738, 1246050889, 7), (2504949, 1246044706, 7), (2603368,
  1245929031, 1)]),
  ([], [(2731270, 1245781762, 25), (2800295, 1245703683, 21), (3002120, 1245480816, 8), (3068254, 1245409495, 4), (3102829, 1245372535, 2)])]

theorem left42_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 376, nearZero⟩ .left 14 5 8 3 42 19 14 14 [(0, 14)] left42_2Hard left42_2Cuts 4 6 = true
  := by decide +kernel

theorem left42_2Table : hardAll true 42 0 left42_2Hard = true := by decide +kernel

theorem left42_2Codes : codes true 42 0 left42_2Cuts = true := by decide +kernel

def left42_3Hard : List Nat := []

def left42_3Cuts : Marks := [([], [(3217104, 1245251945, 27), (3353939, 1245110634, 19), (3402288, 1245061488, 16), (3465963, 1244997376, 12), (3488633, 1244974716, 11),
  (3526268, 1244937288, 8), (3537543, 1244926121, 8)]),
  ([], [(3738149, 1244730907, 27), (3846945, 1244627713, 21), (3937827, 1244542908, 15), (3939019, 1244541803, 15), (3952130, 1244529674, 14), (4048713,
  1244441113, 8), (4169775, 1244332031, 1)])]

theorem left42_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 376, nearZero⟩ .left 14 5 8 3 42 19 14 14 [(0, 14)] left42_3Hard left42_3Cuts 6 8 = true
  := by decide +kernel

theorem left42_3Table : hardAll true 42 0 left42_3Hard = true := by decide +kernel

theorem left42_3Codes : codes true 42 0 left42_3Cuts = true := by decide +kernel

def left42_4Hard : List Nat := []

def left42_4Cuts : Marks := [([], [(4292769, 1244223340, 25), (4385641, 1244142654, 20), (4461968, 1244077216, 15), (4515714, 1244031603, 12), (4630767, 1243935224, 5)]),
  ([], [(4911293, 1243707219, 20), (4941429, 1243683296, 18), (4953677, 1243673603, 17), (4986916, 1243647390, 15), (5045581, 1243601443, 12), (5219616,
  1243467464, 1)])]

theorem left42_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 376, nearZero⟩ .left 14 5 8 3 42 19 14 14 [(0, 14)] left42_4Hard left42_4Cuts 8 10 =
  true := by decide +kernel

theorem left42_4Table : hardAll true 42 0 left42_4Hard = true := by decide +kernel

theorem left42_4Codes : codes true 42 0 left42_4Cuts = true := by decide +kernel

def left42_5Hard : List Nat := []

def left42_5Cuts : Marks := [([], [(5285568, 1243417583, 29), (5452885, 1243293170, 19), (5495042, 1243262297, 16), (5754452, 1243076366, 0)]),
  ([], [(6070752, 1242858687, 13), (6155505, 1242801968, 8), (6221582, 1242758204, 4)])]

theorem left42_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 376, nearZero⟩ .left 14 5 8 3 42 19 14 14 [(0, 14)] left42_5Hard left42_5Cuts 10 12 =
  true := by decide +kernel

theorem left42_5Table : hardAll true 42 0 left42_5Hard = true := by decide +kernel

theorem left42_5Codes : codes true 42 0 left42_5Cuts = true := by decide +kernel

def left42_6Hard : List Nat := []

def left42_6Cuts : Marks := [([], [(6483979, 1242588253, 20), (6555739, 1242542814, 15), (6807467, 1242386811, 0)]),
  ([], [(6822283, 1242377789, 31), (6866971, 1242350686, 28), (6928408, 1242313683, 25), (7038437, 1242248151, 18), (7063439, 1242233389, 16), (7293961,
  1242099508, 2)])]

theorem left42_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 376, nearZero⟩ .left 14 5 8 3 42 19 14 14 [(0, 14)] left42_6Hard left42_6Cuts 12 14 =
  true := by decide +kernel

theorem left42_6Table : hardAll true 42 0 left42_6Hard = true := by decide +kernel

theorem left42_6Codes : codes true 42 0 left42_6Cuts = true := by decide +kernel

def left42_7Hard : List Nat := []

def left42_7Cuts : Marks := [([], [(7431010, 1242021763, 26), (7502621, 1241981673, 22), (7549756, 1241955483, 19), (7641128, 1241905150, 13), (7653657, 1241898293, 12),
  (7695651, 1241875387, 10), (7753769, 1241843885, 6)]),
  ([], [(8004172, 1241710708, 23), (8194604, 1241612119, 11), (8228399, 1241594859, 9)])]

theorem left42_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 376, nearZero⟩ .left 14 5 8 3 42 19 14 14 [(0, 14)] left42_7Hard left42_7Cuts 14 16 =
  true := by decide +kernel

theorem left42_7Table : hardAll true 42 0 left42_7Hard = true := by decide +kernel

theorem left42_7Codes : codes true 42 0 left42_7Cuts = true := by decide +kernel

def left43_0Hard : List Nat := []

def left43_0Cuts : Marks := [([], [(63932, 1241387082, 28), (101820, 1241312782, 25), (130434, 1241257106, 24), (233837, 1241058989, 17), (271068, 1240988814, 15), (271522,
  1240987962, 15), (281012, 1240970173, 14), (473818, 1240617007, 3)]),
  ([], [(590748, 1240410213, 27), (651262, 1240305293, 24), (732544, 1240166556, 19), (753310, 1240131508, 18), (806373, 1240042666, 14), (838244,
  1239989798, 12), (996151, 1239733151, 3)])]

theorem left43_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 375, nearZero⟩ .left 14 5 8 3 43 19 14 14 [(0, 14)] left43_0Hard left43_0Cuts 0 2 = true
  := by decide +kernel

theorem left43_0Table : hardAll true 43 0 left43_0Hard = true := by decide +kernel

theorem left43_0Codes : codes true 43 0 left43_0Cuts = true := by decide +kernel

def left43_1Hard : List Nat := []

def left43_1Cuts : Marks := [([], [(1190846, 1239428362, 23), (1193220, 1239424722, 23), (1201933, 1239411378, 22), (1335923, 1239209182, 14), (1343258, 1239198275, 14),
  (1423961, 1239079337, 9), (1440514, 1239055183, 8), (1478674, 1238999808, 5), (1487596, 1238986923, 5)]),
  ([], [(1584413, 1238848584, 31), (1721458, 1238657294, 22), (1822306, 1238519809, 16), (1915295, 1238395422, 11), (1957424, 1238339803, 8), (2008602,
  1238272846, 5)])]

theorem left43_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 375, nearZero⟩ .left 14 5 8 3 43 19 14 14 [(0, 14)] left43_1Hard left43_1Cuts 2 4 = true
  := by decide +kernel

theorem left43_1Table : hardAll true 43 0 left43_1Hard = true := by decide +kernel

theorem left43_1Codes : codes true 43 0 left43_1Cuts = true := by decide +kernel

def left43_2Hard : List Nat := []

def left43_2Cuts : Marks := [([], [(2133865, 1238111707, 29), (2182794, 1238049803, 26), (2229338, 1237991445, 23), (2239409, 1237978884, 23), (2446781, 1237725452, 10),
  (2450755, 1237720690, 10), (2480858, 1237684731, 8), (2533755, 1237622024, 5), (2544277, 1237609622, 4), (2550670, 1237602100, 4), (2614488,
  1237527481, 0)]),
  ([], [(2632367, 1237506730, 31), (2767450, 1237352106, 23), (2885277, 1237220258, 15), (2891784, 1237213057, 15), (3045673, 1237045145, 6), (3074153,
  1237014563, 4)])]

theorem left43_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 375, nearZero⟩ .left 14 5 8 3 43 19 14 14 [(0, 14)] left43_2Hard left43_2Cuts 4 6 = true
  := by decide +kernel

theorem left43_2Table : hardAll true 43 0 left43_2Hard = true := by decide +kernel

theorem left43_2Codes : codes true 43 0 left43_2Cuts = true := by decide +kernel

def left43_3Hard : List Nat := []

def left43_3Cuts : Marks := [([], [(3166044, 1236916921, 30), (3299160, 1236778197, 22), (3415494, 1236659524, 15), (3514270, 1236560583, 9)]),
  ([], [(3763310, 1236318267, 26), (3873546, 1236214151, 19), (4047162, 1236053914, 8), (4096948, 1236008788, 5)])]

theorem left43_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 375, nearZero⟩ .left 14 5 8 3 43 19 14 14 [(0, 14)] left43_3Hard left43_3Cuts 6 8 = true
  := by decide +kernel

theorem left43_3Table : hardAll true 43 0 left43_3Hard = true := by decide +kernel

theorem left43_3Codes : codes true 43 0 left43_3Cuts = true := by decide +kernel

def left43_4Hard : List Nat := []

def left43_4Cuts : Marks := [([], [(4461266, 1235689205, 15), (4617712, 1235557464, 6)]),
  ([], [(4785249, 1235419853, 27), (4862092, 1235357900, 23), (5006856, 1235243117, 14), (5024171, 1235229554, 13), (5173532, 1235113996, 4), (5181747,
  1235107715, 3), (5197416, 1235095754, 2)])]

theorem left43_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 375, nearZero⟩ .left 14 5 8 3 43 19 14 14 [(0, 14)] left43_4Hard left43_4Cuts 8 10 =
  true := by decide +kernel

theorem left43_4Table : hardAll true 43 0 left43_4Hard = true := by decide +kernel

theorem left43_4Codes : codes true 43 0 left43_4Cuts = true := by decide +kernel

def left43_5Hard : List Nat := []

def left43_5Cuts : Marks := [([], [(5287901, 1235027218, 29), (5377279, 1234960405, 23), (5498598, 1234871090, 16), (5558852, 1234827310, 12), (5642924, 1234766851, 7), (5651114,
  1234760999, 7)]),
  ([], [(5783281, 1234667514, 31), (5885075, 1234596691, 24), (5948258, 1234553239, 20), (6048310, 1234485207, 14), (6262512, 1234342683, 1)])]

theorem left43_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 375, nearZero⟩ .left 14 5 8 3 43 19 14 14 [(0, 14)] left43_5Hard left43_5Cuts 10 12 =
  true := by decide +kernel

theorem left43_5Table : hardAll true 43 0 left43_5Hard = true := by decide +kernel

theorem left43_5Codes : codes true 43 0 left43_5Cuts = true := by decide +kernel

def left43_6Hard : List Nat := []

def left43_6Cuts : Marks := [([], [(6564141, 1234148911, 15), (6584870, 1234135881, 14), (6681864, 1234075388, 8)]),
  ([], [(6839536, 1233978697, 30), (7090721, 1233828727, 15), (7141798, 1233798825, 12), (7178837, 1233777263, 9), (7216105, 1233755672, 7), (7253950,
  1233733852, 5), (7291399, 1233712365, 2), (7330074, 1233690281, 0)])]

theorem left43_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 375, nearZero⟩ .left 14 5 8 3 43 19 14 14 [(0, 14)] left43_6Hard left43_6Cuts 12 14 =
  true := by decide +kernel

theorem left43_6Table : hardAll true 43 0 left43_6Hard = true := by decide +kernel

theorem left43_6Codes : codes true 43 0 left43_6Cuts = true := by decide +kernel

def left43_7Hard : List Nat := []

def left43_7Cuts : Marks := [([], [(7596116, 1233541263, 16), (7601172, 1233538479, 16), (7638006, 1233518249, 13)]),
  ([(1, .cols .cell .cell)], [(7966709, 1233341763, 25), (8228522, 1233206186, 9), (8264012, 1233188136, 7)])]

theorem left43_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 375, nearZero⟩ .left 14 5 8 3 43 19 14 14 [(0, 13), (0, 14)] left43_7Hard left43_7Cuts
  14 16 = true := by decide +kernel

theorem left43_7Table : hardAll true 43 0 left43_7Hard = true := by decide +kernel

theorem left43_7Codes : codes true 43 0 left43_7Cuts = true := by decide +kernel

def left44_0Hard : List Nat := []

def left44_0Cuts : Marks := [([], [(120462, 1232887853, 24), (131542, 1232866345, 23), (136698, 1232856355, 23), (179135, 1232774588, 21), (282721, 1232578361, 14), (291675,
  1232561619, 14), (350288, 1232452873, 10), (431174, 1232305177, 5), (434803, 1232298614, 5), (466831, 1232240925, 3), (492485, 1232195017, 1),
  (515217, 1232154558, 0)]),
  ([], [(582697, 1232035667, 28), (713684, 1231809914, 20)])]

theorem left44_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 374, nearZero⟩ .left 14 5 8 3 44 19 14 14 [(0, 14)] left44_0Hard left44_0Cuts 0 2 = true
  := by decide +kernel

theorem left44_0Table : hardAll true 44 0 left44_0Hard = true := by decide +kernel

theorem left44_0Codes : codes true 44 0 left44_0Cuts = true := by decide +kernel

def left44_1Hard : List Nat := []

def left44_1Cuts : Marks := [([], [(1072582, 1231223393, 30), (1078832, 1231213572, 30), (1174202, 1231065319, 24), (1182650, 1231052329, 23), (1352924, 1230795312, 13),
  (1409057, 1230712541, 9), (1421356, 1230694533, 9), (1441599, 1230664989, 8)]),
  ([], [(1583802, 1230460836, 31), (1599774, 1230438269, 30), (1745083, 1230236228, 21), (1775662, 1230194447, 19), (1790328, 1230174496, 18), (1888951,
  1230041819, 12), (1911478, 1230011870, 11), (2039842, 1229843683, 3)])]

theorem left44_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 374, nearZero⟩ .left 14 5 8 3 44 19 14 14 [(0, 14)] left44_1Hard left44_1Cuts 2 4 = true
  := by decide +kernel

theorem left44_1Table : hardAll true 44 0 left44_1Hard = true := by decide +kernel

theorem left44_1Codes : codes true 44 0 left44_1Cuts = true := by decide +kernel

def left44_2Hard : List Nat := []

def left44_2Cuts : Marks := [([], [(2288402, 1229529509, 20), (2327879, 1229480951, 17), (2358782, 1229443189, 16), (2373549, 1229425221, 15), (2418487, 1229370845, 12),
  (2463314, 1229317051, 9), (2527261, 1229241077, 5)]),
  ([], [(2639085, 1229110339, 30), (2668970, 1229075846, 29), (2690973, 1229050571, 27), (2765941, 1228965199, 23), (2946298, 1228764441, 12), (2951334,
  1228758927, 11), (3091147, 1228607776, 3)])]

theorem left44_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 374, nearZero⟩ .left 14 5 8 3 44 19 14 14 [(0, 14)] left44_2Hard left44_2Cuts 4 6 = true
  := by decide +kernel

theorem left44_2Table : hardAll true 44 0 left44_2Hard = true := by decide +kernel

theorem left44_2Codes : codes true 44 0 left44_2Cuts = true := by decide +kernel

def left44_3Hard : List Nat := []

def left44_3Cuts : Marks := [([], [(3273529, 1228416049, 24), (3327044, 1228360925, 20), (3361746, 1228325448, 18), (3396143, 1228290489, 16), (3620027, 1228067841, 3)]),
  ([], [(3728121, 1227963290, 28), (3877289, 1227822035, 19), (3898089, 1227802611, 18), (4017526, 1227692336, 10), (4086941, 1227629217, 6), (4167504,
  1227556834, 1), (4186717, 1227539709, 0)])]

theorem left44_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 374, nearZero⟩ .left 14 5 8 3 44 19 14 14 [(0, 14)] left44_3Hard left44_3Cuts 6 8 = true
  := by decide +kernel

theorem left44_3Table : hardAll true 44 0 left44_3Hard = true := by decide +kernel

theorem left44_3Codes : codes true 44 0 left44_3Cuts = true := by decide +kernel

def left44_4Hard : List Nat := []

def left44_4Cuts : Marks := [([], [(4314070, 1227427506, 24), (4442419, 1227316679, 16), (4443445, 1227315802, 16), (4509997, 1227259214, 12)]),
  ([], [(4780681, 1227034945, 28), (5014050, 1226848865, 13)])]

theorem left44_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 374, nearZero⟩ .left 14 5 8 3 44 19 14 14 [(0, 14)] left44_4Hard left44_4Cuts 8 10 =
  true := by decide +kernel

theorem left44_4Table : hardAll true 44 0 left44_4Hard = true := by decide +kernel

theorem left44_4Codes : codes true 44 0 left44_4Cuts = true := by decide +kernel

def left44_5Hard : List Nat := []

def left44_5Cuts : Marks := [([], [(5380334, 1226569523, 23), (5387341, 1226564325, 23), (5498789, 1226482339, 16), (5561388, 1226436863, 12)]),
  ([], [(5897716, 1226199355, 24), (6026256, 1226111509, 16), (6269535, 1225949469, 1)])]

theorem left44_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 374, nearZero⟩ .left 14 5 8 3 44 19 14 14 [(0, 14)] left44_5Hard left44_5Cuts 10 12 =
  true := by decide +kernel

theorem left44_5Table : hardAll true 44 0 left44_5Hard = true := by decide +kernel

theorem left44_5Codes : codes true 44 0 left44_5Cuts = true := by decide +kernel

def left44_6Hard : List Nat := []

def left44_6Cuts : Marks := [([], [(6312490, 1225921414, 30), (6363677, 1225888197, 27), (6552317, 1225767748, 16), (6787538, 1225621750, 1), (6802243, 1225612773, 0)]),
  ([], [(6995777, 1225496225, 21), (7102033, 1225433474, 14), (7141605, 1225410325, 12), (7178204, 1225389018, 9), (7329383, 1225302061, 0)])]

theorem left44_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 374, nearZero⟩ .left 14 5 8 3 44 19 14 14 [(0, 14)] left44_6Hard left44_6Cuts 12 14 =
  true := by decide +kernel

theorem left44_6Table : hardAll true 44 0 left44_6Hard = true := by decide +kernel

theorem left44_6Codes : codes true 44 0 left44_6Cuts = true := by decide +kernel

def left44_7Hard : List Nat := []

def left44_7Cuts : Marks := [([(10, .cols .cell .cell)], [(7359950, 1225284683, 30), (7366750, 1225280826, 30), (7605772, 1225147334, 15), (7753908, 1225066587, 6)]),
  ([], [])]

theorem left44_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 374, nearZero⟩ .left 14 5 8 3 44 19 14 14 [(0, 13), (0, 14)] left44_7Hard left44_7Cuts
  14 16 = true := by decide +kernel

theorem left44_7Table : hardAll true 44 0 left44_7Hard = true := by decide +kernel

theorem left44_7Codes : codes true 44 0 left44_7Cuts = true := by decide +kernel

def left45_0Hard : List Nat := []

def left45_0Cuts : Marks := [([(2, .cols .cell (.cols .cell .cell))], [(26346, 1224684223, 30), (70766, 1224596401, 27), (74424, 1224589211, 27), (125520, 1224489410, 24),
  (145169, 1224451350, 23), (229888, 1224289238, 17), (254838, 1224242101, 16), (304820, 1224148485, 13), (311706, 1224135672, 12), (344465,
  1224074993, 10), (378223, 1224012938, 8), (420522, 1223935855, 6), (434039, 1223911378, 5), (500426, 1223792242, 1), (501006, 1223791209, 1),
  (504990, 1223784117, 1)]),
  ([], [(566722, 1223675033, 29), (591729, 1223631271, 27), (655454, 1223520848, 23), (655912, 1223520060, 23), (691725, 1223458688, 21), (970730,
  1222996654, 4), (985670, 1222972688, 3)])]

theorem left45_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 373, nearZero⟩ .left 14 5 8 3 45 19 14 14 [(0, 12), (0, 13), (0, 14)] left45_0Hard
  left45_0Cuts 0 2 = true := by decide +kernel

theorem left45_0Table : hardAll true 45 0 left45_0Hard = true := by decide +kernel

theorem left45_0Codes : codes true 45 0 left45_0Cuts = true := by decide +kernel

def left45_1Hard : List Nat := []

def left45_1Cuts : Marks := [([], [(1235550, 1222582890, 20), (1317905, 1222458817, 15), (1430989, 1222291842, 8), (1436301, 1222284092, 8), (1481665, 1222218256, 5)]),
  ([], [(1584170, 1222071698, 31), (1685713, 1221929456, 25), (1692809, 1221919623, 24), (1830185, 1221731951, 16), (1861397, 1221690013, 14), (1908431,
  1221627296, 11), (1921120, 1221610475, 10), (1923829, 1221606888, 10), (1984644, 1221526878, 6), (2005625, 1221499493, 5), (2050494, 1221441296,
  2)])]

theorem left45_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 373, nearZero⟩ .left 14 5 8 3 45 19 14 14 [(0, 14)] left45_1Hard left45_1Cuts 2 4 = true
  := by decide +kernel

theorem left45_1Table : hardAll true 45 0 left45_1Hard = true := by decide +kernel

theorem left45_1Codes : codes true 45 0 left45_1Cuts = true := by decide +kernel

def left45_2Hard : List Nat := []

def left45_2Cuts : Marks := [([], [(2259731, 1221176383, 22), (2334504, 1221084221, 17), (2354665, 1221059591, 16), (2365276, 1221046665, 15), (2384560, 1221023238, 14),
  (2443562, 1220952081, 10)]),
  ([], [(2747086, 1220597945, 24), (2748102, 1220596793, 24), (2793096, 1220545941, 21), (2886781, 1220441364, 15), (3103283, 1220206212, 2), (3125183,
  1220182918, 1)])]

theorem left45_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 373, nearZero⟩ .left 14 5 8 3 45 19 14 14 [(0, 14)] left45_2Hard left45_2Cuts 4 6 = true
  := by decide +kernel

theorem left45_2Table : hardAll true 45 0 left45_2Hard = true := by decide +kernel

theorem left45_2Codes : codes true 45 0 left45_2Cuts = true := by decide +kernel

def left45_3Hard : List Nat := []

def left45_3Cuts : Marks := [([(6, .cols .cell .cell)], [(3167844, 1220137795, 30), (3249888, 1220051946, 25), (3266853, 1220034344, 24), (3404753, 1219893154, 16), (3459066,
  1219838447, 12), (3557668, 1219740400, 6), (3573386, 1219724921, 5), (3576737, 1219721626, 5), (3580552, 1219717877, 5), (3590014, 1219708588, 4),
  (3598669, 1219700105, 4), (3616376, 1219682789, 3)]),
  ([], [(3758626, 1219545504, 26), (3878329, 1219432445, 19), (3951156, 1219364735, 14), (4180588, 1219156550, 0)])]

theorem left45_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 373, nearZero⟩ .left 14 5 8 3 45 19 14 14 [(0, 13), (0, 14)] left45_3Hard left45_3Cuts 6
  8 = true := by decide +kernel

theorem left45_3Table : hardAll true 45 0 left45_3Hard = true := by decide +kernel

theorem left45_3Codes : codes true 45 0 left45_3Cuts = true := by decide +kernel

def left45_4Hard : List Nat := []

def left45_4Cuts : Marks := [([], [(4344614, 1219012312, 22), (4367626, 1218992374, 21), (4444341, 1218926419, 16), (4486557, 1218890461, 14), (4635315, 1218765609, 5), (4644952,
  1218757618, 4)]),
  ([], [(4794734, 1218634937, 27), (4941021, 1218517778, 18)])]

theorem left45_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 373, nearZero⟩ .left 14 5 8 3 45 19 14 14 [(0, 14)] left45_4Hard left45_4Cuts 8 10 =
  true := by decide +kernel

theorem left45_4Table : hardAll true 45 0 left45_4Hard = true := by decide +kernel

theorem left45_4Codes : codes true 45 0 left45_4Cuts = true := by decide +kernel

def left45_5Hard : List Nat := []

def left45_5Cuts : Marks := [([], [(5249031, 1218279317, 31), (5259418, 1218271464, 30)]),
  ([(2, .cols (.cols .cell .cell) .cell)], [(5904532, 1217806039, 23), (6077764, 1217688130, 13), (6102832, 1217671301, 11), (6261344, 1217566219, 1),
  (6261588, 1217566059, 1), (6263072, 1217565087, 1)])]

theorem left45_5Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 373, nearZero⟩ .left 14 5 8 3 45 19 14 14 [(0, 12), (0, 13), (0, 14)] left45_5Hard
  left45_5Cuts 10 12 = true := by decide +kernel

theorem left45_5Table : hardAll true 45 0 left45_5Hard = true := by decide +kernel

theorem left45_5Codes : codes true 45 0 left45_5Cuts = true := by decide +kernel

def left45_6Hard : List Nat := []

def left45_6Cuts : Marks := [([], [(6313686, 1217532018, 30), (6322189, 1217526486, 30), (6340490, 1217514598, 29), (6613938, 1217340440, 12), (6661690, 1217310676, 9)]),
  ([], [(6837070, 1217202964, 30)])]

theorem left45_6Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 373, nearZero⟩ .left 14 5 8 3 45 19 14 14 [(0, 14)] left45_6Hard left45_6Cuts 12 14 =
  true := by decide +kernel

theorem left45_6Table : hardAll true 45 0 left45_6Hard = true := by decide +kernel

theorem left45_6Codes : codes true 45 0 left45_6Cuts = true := by decide +kernel

def left45_7Hard : List Nat := [7683012]

def left45_7Cuts : Marks := [([], [(7393235, 1216877217, 28), (7431641, 1216855568, 26), (7479799, 1216828571, 23), (7709902, 1216701801, 9), (7799035, 1216653664, 3)]),
  ([], [(7916564, 1216590996, 28), (8046887, 1216522554, 20), (8200196, 1216443418, 11), (8200415, 1216443305, 11), (8373879, 1216355512, 0)])]

theorem left45_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 373, nearZero⟩ .left 14 5 8 3 45 19 14 14 [(0, 14)] left45_7Hard left45_7Cuts 14 16 =
  true := by decide +kernel

theorem left45_7Table : hardAll true 45 0 left45_7Hard = true := by decide +kernel

theorem left45_7Codes : codes true 45 0 left45_7Cuts = true := by decide +kernel

def left46_0Hard : List Nat := []

def left46_0Cuts : Marks := [([], [(1362, 1216345400, 31), (43433, 1216261704, 29), (47524, 1216253611, 29), (54920, 1216238998, 28), (108511, 1216133872, 25), (182615,
  1215990674, 20), (217137, 1215924806, 18), (232312, 1215896019, 17), (328863, 1215715210, 11), (374543, 1215631054, 9), (470218, 1215457604, 3)]),
  ([], [(559890, 1215298406, 29), (589026, 1215247364, 28), (599601, 1215228919, 27), (619593, 1215194169, 26), (645143, 1215149982, 24), (646021,
  1215148469, 24), (664258, 1215117087, 23), (669822, 1215107539, 23), (672251, 1215103373, 22), (715963, 1215028801, 20), (834134, 1214830739, 13),
  (881491, 1214752783, 10), (900719, 1214721357, 9), (976017, 1214599538, 4), (996015, 1214567513, 3), (1032119, 1214510040, 1)])]

theorem left46_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 372, nearZero⟩ .left 14 5 8 3 46 19 14 14 [(0, 14)] left46_0Hard left46_0Cuts 0 2 = true
  := by decide +kernel

theorem left46_0Table : hardAll true 46 0 left46_0Hard = true := by decide +kernel

theorem left46_0Codes : codes true 46 0 left46_0Cuts = true := by decide +kernel

def left46_1Hard : List Nat := []

def left46_1Cuts : Marks := [([], [(1060997, 1214464386, 31), (1111140, 1214385772, 28), (1163021, 1214305303, 25), (1196437, 1214253935, 22), (1209588, 1214233818, 22),
  (1383003, 1213973598, 11), (1443575, 1213884868, 7), (1516234, 1213779866, 3)]),
  ([], [(1621547, 1213630379, 29), (1686788, 1213539340, 25), (1785073, 1213404394, 19), (1848111, 1213319208, 15), (1906110, 1213241752, 11), (1930593,
  1213209316, 10), (1945077, 1213190201, 9), (1950271, 1213183359, 8), (2013806, 1213100217, 5)])]

theorem left46_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 372, nearZero⟩ .left 14 5 8 3 46 19 14 14 [(0, 14)] left46_1Hard left46_1Cuts 2 4 = true
  := by decide +kernel

theorem left46_1Table : hardAll true 46 0 left46_1Hard = true := by decide +kernel

theorem left46_1Codes : codes true 46 0 left46_1Cuts = true := by decide +kernel

def left46_2Hard : List Nat := []

def left46_2Cuts : Marks := [([], [(2272989, 1212771321, 21), (2287977, 1212752789, 20), (2330456, 1212700550, 17), (2456478, 1212547981, 10), (2555453, 1212430620, 4)]),
  ([], [(2828025, 1212118120, 19), (2830077, 1212115826, 19), (2958764, 1211973558, 11), (2966930, 1211964638, 10), (3074050, 1211848818, 4)])]

theorem left46_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 372, nearZero⟩ .left 14 5 8 3 46 19 14 14 [(0, 14)] left46_2Hard left46_2Cuts 4 6 = true
  := by decide +kernel

theorem left46_2Table : hardAll true 46 0 left46_2Hard = true := by decide +kernel

theorem left46_2Codes : codes true 46 0 left46_2Cuts = true := by decide +kernel

def left46_3Hard : List Nat := []

def left46_3Cuts : Marks := [([], [(3167891, 1211749118, 30), (3370661, 1211539125, 18), (3478182, 1211430684, 11), (3500716, 1211408206, 10), (3549983, 1211359358, 7), (3602237,
  1211307985, 4), (3612990, 1211297470, 3)]),
  ([(17, .cols .cell .cell)], [(3814132, 1211104176, 23), (3830923, 1211088329, 22), (3920214, 1211004779, 16), (3924332, 1211000955, 16), (3924792,
  1211000527, 16), (3953323, 1210974106, 14), (4053910, 1210881921, 8), (4095932, 1210843849, 6), (4187913, 1210761402, 0)])]

theorem left46_3Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 372, nearZero⟩ .left 14 5 8 3 46 19 14 14 [(0, 13), (0, 14)] left46_3Hard left46_3Cuts 6
  8 = true := by decide +kernel

theorem left46_3Table : hardAll true 46 0 left46_3Hard = true := by decide +kernel

theorem left46_3Codes : codes true 46 0 left46_3Cuts = true := by decide +kernel

def left46_4Hard : List Nat := [4414919]

def left46_4Cuts : Marks := [([], [(4296339, 1210665750, 25), (4303261, 1210659698, 25), (4632602, 1210379233, 5)]),
  ([], [(4802659, 1210239896, 26), (4846214, 1210204786, 24), (4858517, 1210194910, 23), (4888761, 1210170709, 21), (4892184, 1210167977, 21), (5167354,
  1209952870, 4)])]

theorem left46_4Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 372, nearZero⟩ .left 14 5 8 3 46 19 14 14 [(0, 14)] left46_4Hard left46_4Cuts 8 10 =
  true := by decide +kernel

theorem left46_4Table : hardAll true 46 0 left46_4Hard = true := by decide +kernel

theorem left46_4Codes : codes true 46 0 left46_4Cuts = true := by decide +kernel

end AsIf.Digamma
