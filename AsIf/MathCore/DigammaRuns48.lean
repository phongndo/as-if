import AsIf.MathCore.DigammaCodes
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run15. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run15_7Hard : List Nat := []

def run15_7Cuts : Marks := [([], []),
  ([(2, .cols .cell (.cols .cell .cell))], [(2570411, 1091393062, 3)]),
  ([(2, .cols .cell (.cols .cell .cell))], [(2831991, 1093703032, 9)]),
  ([], [(3145650, 1091046585, 2)]),
  ([], [(3224970, 1092967507, 7)]),
  ([], [(3422913, 1089511901, 0)]),
  ([], []),
  ([], [(3954618, 1090596104, 1)])]

theorem run15_7Sweep : Plane.slim ⟨100, 238, 282, 152, 11, 8, 378, byParts⟩ 8 3 33 11 7 8 261895 0 15 10 32768 119 195 [(10, 1), (10, 2), (10, 3)]
  [(3, 9), (2, 1)] run15_7Hard run15_7Cuts 8 16 = true := by decide +kernel

theorem run15_7Table : hardAll true 79 0 run15_7Hard = true := by decide +kernel

theorem run15_7Codes : codes true 79 0 run15_7Cuts = true := by decide +kernel

def run15_8Hard : List Nat := [3742953]

def run15_8Cuts : Marks := [([(1, .cols .cell .cell), (2, .cols .cell .cell), (3, .cols .cell (.rows .cell .cell)), (5, .cols .cell .cell)], [(2183144, 1049317141, 2), (2325705,
  1087827618, 12), (2345931, 1087404235, 11)]),
  ([(2, .cols .cell .cell), (3, .cols .cell .cell)], [(2514918, 1066608943, 3)]),
  ([(1, .cols .cell .cell), (2, .cols .cell .cell), (3, .cols .cell .cell), (5, .cols .cell .cell)], [(2631912, 1050712098, 2), (2670057, 3190001052,
  1), (2746587, 1082641490, 7), (2782440, 1051167307, 2)]),
  ([(1, .cols .cell .cell), (2, .cols (.rows .cell .cell) .cell), (8, .cols .cell .cell)], [(3101929, 3187189303, 1)]),
  ([(1, .cols .cell .cell), (2, .cols .cell .cell)], [(3339229, 1081599605, 7)]),
  ([(2, .cols .cell .cell), (3, .cols .cell .cell), (8, .cols .cell .cell)], [(3417571, 1074946622, 4), (3634412, 3219420026, 0), (3649257, 3180943781,
  1)]),
  ([(1, .cols .cell .cell), (2, .cols (.rows .cell (.rows (.rows .cell .cell) .cell)) .cell), (3, .cols .cell .cell), (4, .cols .cell .cell)],
  [(3830761, 3178587979, 1), (3850729, 3178149684, 1)]),
  ([(1, .cols .cell .cell), (2, .cols (.rows .cell (.rows .cell (.rows .cell (.rows .cell (.rows .cell (.rows .cell .cell)))))) .cell), (3, .cols .cell
  .cell)], [(3946732, 3219204900, 0), (3977933, 1087245203, 11), (4091882, 3205417093, 1), (4135657, 3171972281, 1)])]

theorem run15_8Sweep : Plane.slim ⟨100, 238, 282, 152, 11, 8, 378, byParts⟩ 8 2 33 11 7 8 261895 0 15 10 32768 195 237 [(4, 0), (5, 0), (6, 0), (7,
  0), (8, 0), (9, 0), (10, 0), (10, 1), (10, 2)] [(2, 7), (1, 7)] run15_8Hard run15_8Cuts 8 16 = true := by decide +kernel

theorem run15_8Table : hardAll true 79 0 run15_8Hard = true := by decide +kernel

theorem run15_8Codes : codes true 79 0 run15_8Cuts = true := by decide +kernel

def run15_9Hard : List Nat := [4138997]

def run15_9Cuts : Marks := [([(17, .cols .cell .cell)], []),
  ([(17, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3572718, 3226418545, 16)]),
  ([(16, .cols .cell .cell)], [(3696889, 3251486892, 6)]),
  ([(16, .cols .cell .cell)], [])]

theorem run15_9Sweep : Plane.slim ⟨100, 238, 282, 152, 11, 8, 378, byParts⟩ 8 1 33 11 7 8 261895 0 15 10 32768 237 256 [(10, 0), (10, 1)] [(1, 2), (0,
  15)] run15_9Hard run15_9Cuts 8 16 = true := by decide +kernel

theorem run15_9Table : hardAll true 79 0 run15_9Hard = true := by decide +kernel

theorem run15_9Codes : codes true 79 0 run15_9Cuts = true := by decide +kernel

def run15_10Hard : List Nat := [4237315]

def run15_10Cuts : Marks := [([], [(4246536, 1110102233, 18)]),
  ([], []),
  ([], [(4916514, 1099927813, 3)]),
  ([], [(5020683, 1107819885, 15)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run15_10Sweep : Plane.slim ⟨100, 238, 282, 152, 11, 8, 378, byParts⟩ 8 2 33 11 7 8 261895 0 15 10 32768 1 47 [(10, 0), (10, 1), (10, 2)] [(0,
  14), (1, 8), (2, 4)] run15_10Hard run15_10Cuts 16 24 = true := by decide +kernel

theorem run15_10Table : hardAll true 79 0 run15_10Hard = true := by decide +kernel

theorem run15_10Codes : codes true 79 0 run15_10Cuts = true := by decide +kernel

def run15_11Hard : List Nat := []

def run15_11Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(5917780, 1095566933, 4), (5987661, 1095978620, 5)]),
  ([], [(6161775, 1094307586, 0)])]

theorem run15_11Sweep : Plane.slim ⟨100, 238, 282, 152, 11, 8, 378, byParts⟩ 8 3 33 11 7 8 261895 0 15 10 32768 47 119 [(10, 2), (10, 3)] [(2, 4), (3,
  7)] run15_11Hard run15_11Cuts 16 24 = true := by decide +kernel

theorem run15_11Table : hardAll true 79 0 run15_11Hard = true := by decide +kernel

theorem run15_11Codes : codes true 79 0 run15_11Cuts = true := by decide +kernel

def run15_12Hard : List Nat := []

def run15_12Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([(2, .cols .cell .cell)], []),
  ([(2, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run15_12Sweep : Plane.slim ⟨100, 238, 282, 152, 11, 8, 378, byParts⟩ 8 3 33 11 7 8 261895 0 15 10 32768 119 195 [(10, 1), (10, 2), (10, 3)]
  [(3, 9), (2, 1)] run15_12Hard run15_12Cuts 16 24 = true := by decide +kernel

theorem run15_12Table : hardAll true 79 0 run15_12Hard = true := by decide +kernel

theorem run15_12Codes : codes true 79 0 run15_12Cuts = true := by decide +kernel

def run15_13Hard : List Nat := []

def run15_13Cuts : Marks := [([(1, .cols .cell .cell)], [(4360409, 1083725757, 6), (4441059, 1075295321, 2)]),
  ([(1, .cols .cell .cell)], [(4467432, 1055881261, 0), (4620762, 1083377693, 6), (4661992, 1056385257, 0)]),
  ([(6, .cols .cell (.cols (.rows .cell .cell) .cell))], [(4720598, 1084852475, 7), (4799973, 1071374202, 1)]),
  ([(1, .cols .cell (.rows .cell .cell)), (2, .cols .cell .cell)], []),
  ([], []),
  ([], [(5509861, 1071813989, 1), (5746140, 1082710585, 5)]),
  ([], [(5864927, 1080446696, 4)]),
  ([(1, .cols .cell .cell), (6, .cols .cell .cell)], [(6164193, 1078323434, 3)])]

theorem run15_13Sweep : Plane.slim ⟨100, 238, 282, 152, 11, 8, 378, byParts⟩ 8 2 33 11 7 8 261895 0 15 10 32768 195 233 [(9, 0), (10, 0), (10, 1),
  (10, 2)] [(2, 7), (1, 5)] run15_13Hard run15_13Cuts 16 24 = true := by decide +kernel

theorem run15_13Table : hardAll true 79 0 run15_13Hard = true := by decide +kernel

theorem run15_13Codes : codes true 79 0 run15_13Cuts = true := by decide +kernel

def run15_14Hard : List Nat := []

def run15_14Cuts : Marks := [([(3, .cols .cell .cell), (4, .cols (.rows (.rows (.rows .cell .cell) (.rows (.rows .cell .cell) .cell)) (.rows (.rows .cell (.rows .cell .cell))
  (.rows .cell .cell))) .cell)], [(4209641, 3169888669, 3), (4223465, 3169299893, 3), (4252393, 3168069908, 3), (4259817, 3167754702, 3), (4263657,
  3167591737, 3), (4290537, 3166452364, 3), (4292073, 3166387331, 3), (4367593, 3163199503, 3), (4403177, 3160902738, 3), (4442345, 3157620033, 3),
  (4452329, 3156784868, 3)]),
  ([(2, .cols .cell .cell), (4, .cols (.rows (.rows (.rows (.rows (.rows (.rows .cell .cell) .cell) (.rows .cell (.rows (.rows .cell (.rows .cell
  .cell)) .cell))) (.rows (.rows (.rows .cell .cell) .cell) (.rows .cell .cell))) (.rows (.rows (.rows .cell (.rows .cell (.rows (.rows (.rows .cell
  .cell) .cell) .cell))) (.rows (.rows .cell (.rows .cell .cell)) .cell)) (.rows (.rows (.rows .cell (.rows (.rows .cell (.rows .cell .cell)) (.rows
  .cell .cell))) (.rows (.rows .cell .cell) .cell)) (.rows (.rows (.rows (.rows .cell (.rows .cell .cell)) (.rows .cell .cell)) (.rows .cell (.rows
  .cell (.rows .cell (.rows .cell .cell))))) (.rows (.rows (.rows (.rows .cell .cell) .cell) (.rows (.rows .cell .gone) .gone)) .gone))))) (.rows
  (.rows (.rows (.rows (.rows (.rows (.rows (.rows .gone (.rows .gone .cell)) (.rows .cell .cell)) (.rows .cell (.rows .cell (.rows .cell .cell))))
  (.rows (.rows (.rows .cell .cell) .cell) .cell)) (.rows (.rows .cell (.rows (.rows .cell .cell) .cell)) (.rows .cell .cell))) (.rows (.rows .cell
  (.rows .cell (.rows .cell (.rows .cell .cell)))) (.rows (.rows (.rows .cell .cell) .cell) .cell))) (.rows (.rows .cell (.rows .cell (.rows .cell
  .cell))) (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell) .cell))) (.rows (.rows (.rows .cell .cell) .cell) (.rows (.rows (.rows (.rows .cell
  (.rows .cell .cell)) .cell) (.rows .cell .cell)) (.rows .cell .cell))))) .cell)], [(4458473, 3156271243, 3), (4458985, 3156228452, 3), (4461801,
  3155993133, 3), (4489449, 3153254298, 3), (4509929, 3149841897, 3), (4512233, 3149458340, 3), (4514025, 3149160067, 3), (4525289, 3147286149, 3),
  (4534249, 3145796700, 3), (4536553, 3145099732, 3), (4543977, 3142633507, 3), (4544233, 3142548489, 3), (4544745, 3142378460, 3), (4563177,
  3135184399, 3), (4563433, 3135014617, 3), (4568041, 3131959114, 3), (4574953, 3125805013, 3), (4576745, 3123430365, 3), (4582121, 3111935637, 3),
  (4582377, 3110579365, 3), (4582633, 3109223120, 3), (4582889, 3107866901, 3), (4583145, 3106510709, 3), (4583401, 3105154544, 3), (4583657,
  3103798406, 3), (4583913, 3101099629, 3), (4584169, 3098387459, 3), (4584425, 3095675343, 3), (4584681, 3090530208, 3), (4584937, 3083204636, 3),
  (4585193, 3061958455, 3), (4585449, 931468203, 3), (4585705, 940919846, 3), (4585961, 946343437, 3), (4586217, 949839812, 3), (4586473, 952551500,
  3), (4586729, 955263134, 3), (4586985, 957138014, 3), (4587241, 958493778, 3), (4587497, 959849515, 3), (4587753, 961205225, 3), (4588009,
  962560908, 3), (4588265, 963916565, 3), (4588521, 964981058, 3), (4589033, 966336648, 3), (4589289, 967014422, 3), (4590313, 969725388, 3),
  (4590569, 970403096, 3), (4591081, 971758473, 3), (4591337, 972436141, 3), (4591593, 973096162, 3), (4593641, 975806539, 3), (4594921, 977500309,
  3), (4595945, 978855204, 3), (4597993, 981515905, 3), (4601833, 984055457, 3), (4613865, 990931802, 3), (4617193, 992030954, 3), (4623081,
  993974917, 3), (4634601, 997775779, 3), (4656361, 1001595188, 3), (4659945, 1002185104, 3), (4663273, 1002732739, 3), (4680425, 1005552954, 3),
  (4682985, 1005973563, 3), (4698089, 1007543224, 3)]),
  ([(2, .cols .cell .cell), (3, .cols .cell .cell), (4, .cols (.rows (.rows (.rows (.rows .cell (.rows .cell .cell)) .cell) (.rows (.rows .cell (.rows
  .cell .cell)) .cell)) (.rows (.rows .cell .cell) .cell)) .cell)], [(4741609, 1011108008, 3), (4749289, 1011735861, 3), (4750313, 1011819548, 3),
  (4788713, 1014953073, 3), (4880874, 3204329056, 3), (4917737, 1020218403, 3), (4920553, 1020332007, 3)]),
  ([(2, .cols .cell .cell), (4, .cols (.rows (.rows .cell (.rows .cell .cell)) (.rows .cell .cell)) .cell)], [(4998890, 3204031953, 3)]),
  ([(1, .cols .cell .cell), (4, .cols (.rows (.rows .cell .cell) .cell) .cell)], [(5257449, 1028581382, 3), (5301996, 3218330469, 2), (5339113,
  1030183016, 3), (5373929, 1030862949, 3), (5381865, 1031017692, 3)]),
  ([(3, .cols (.rows .cell .cell) .cell), (4, .cols (.rows (.rows .cell .cell) .cell) .cell)], []),
  ([(3, .cols (.rows .cell .cell) .cell), (4, .cols .cell .cell)], [(5789161, 1035320450, 3), (5969898, 3201682452, 3)]),
  ([(3, .cols .cell .cell), (4, .cols .cell .cell)], [(6034156, 3217893443, 2), (6096875, 3212432748, 2), (6116841, 1038387189, 3), (6226409,
  1039397195, 3)])]

theorem run15_14Sweep : Plane.slim ⟨100, 238, 282, 152, 11, 8, 378, byParts⟩ 8 1 33 11 7 8 261895 0 15 10 32768 233 241 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (10, 1)] [(1, 4)] run15_14Hard run15_14Cuts 16 24 = true := by decide +kernel

theorem run15_14Table : hardAll true 79 0 run15_14Hard = true := by decide +kernel

theorem run15_14Codes1 : codes true 79 0 (someMarks 0 7 run15_14Cuts) = true := by decide +kernel

theorem run15_14Codes2 : codes true 79 0 (someMarks 7 35 run15_14Cuts) = true := by decide +kernel

theorem run15_14Codes3 : codes true 79 0 (someMarks 35 66 run15_14Cuts) = true := by decide +kernel

theorem run15_14Codes : codes true 79 0 run15_14Cuts = true := codes_whole (codes_join (codes_join run15_14Codes1 run15_14Codes2) run15_14Codes3) (by decide +kernel)

def run15_15Hard : List Nat := []

def run15_15Cuts : Marks := [([], []),
  ([], []),
  ([], [(4721400, 3249040736, 7)]),
  ([], [(5037045, 3242473485, 10), (5148159, 3279232132, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run15_15Sweep : Plane.slim ⟨100, 238, 282, 152, 11, 8, 378, byParts⟩ 8 0 33 11 7 8 261895 0 15 10 32768 241 256 [(10, 0)] [(0, 15)]
  run15_15Hard run15_15Cuts 16 24 = true := by decide +kernel

theorem run15_15Table : hardAll true 79 0 run15_15Hard = true := by decide +kernel

theorem run15_15Codes : codes true 79 0 run15_15Cuts = true := by decide +kernel

def run15_16Hard : List Nat := []

def run15_16Cuts : Marks := [([], []),
  ([(1, .cols .cell .cell)], [(6589711, 1105120676, 11), (6689547, 1107850633, 15)]),
  ([], [(6971158, 1102239158, 8)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7980041, 1109234654, 17), (8007184, 1104602054, 11)]),
  ([], [])]

theorem run15_16Sweep : Plane.slim ⟨100, 238, 282, 152, 11, 8, 378, byParts⟩ 8 2 33 11 7 8 261895 0 15 10 32768 1 47 [(10, 0), (10, 1), (10, 2)] [(0,
  14), (1, 8), (2, 4)] run15_16Hard run15_16Cuts 24 32 = true := by decide +kernel

theorem run15_16Table : hardAll true 79 0 run15_16Hard = true := by decide +kernel

theorem run15_16Codes : codes true 79 0 run15_16Cuts = true := by decide +kernel

def run15_17Hard : List Nat := []

def run15_17Cuts : Marks := [([], [(6335583, 1095034758, 2)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7345767, 1094735826, 1)]),
  ([], []),
  ([], []),
  ([], [])]

theorem run15_17Sweep : Plane.slim ⟨100, 238, 282, 152, 11, 8, 378, byParts⟩ 8 3 33 11 7 8 261895 0 15 10 32768 47 119 [(10, 2), (10, 3)] [(2, 4), (3,
  7)] run15_17Hard run15_17Cuts 24 32 = true := by decide +kernel

theorem run15_17Table : hardAll true 79 0 run15_17Hard = true := by decide +kernel

theorem run15_17Codes : codes true 79 0 run15_17Cuts = true := by decide +kernel

def run15_18Hard : List Nat := []

def run15_18Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [(7098564, 1089563032, 0)]),
  ([], []),
  ([], []),
  ([], [(8110266, 1090900382, 2)]),
  ([], [])]

theorem run15_18Sweep : Plane.slim ⟨100, 238, 282, 152, 11, 8, 378, byParts⟩ 8 3 33 11 7 8 261895 0 15 10 32768 119 199 [(10, 2), (10, 3)] [(3, 9),
  (2, 2)] run15_18Hard run15_18Cuts 24 32 = true := by decide +kernel

theorem run15_18Table : hardAll true 79 0 run15_18Hard = true := by decide +kernel

theorem run15_18Codes : codes true 79 0 run15_18Cuts = true := by decide +kernel

end AsIf.Digamma
