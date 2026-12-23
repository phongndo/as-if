import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run2. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run2_10Hard : List Nat := []

def run2_10Cuts : Marks := [([], []),
  ([], [(2665304, 1083195230, 15)]),
  ([], []),
  ([], [(6907267, 1083040175, 3)])]

theorem run2_10Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 12 33 10 14 5 4096 9 3 0 4 552959 630783 [(0, 12)] [(12, 19)]
  run2_10Hard run2_10Cuts 0 4 = true := by decide +kernel

theorem run2_10Table : hardAll true 66 0 run2_10Hard = true := by decide +kernel

theorem run2_10Codes : codes true 66 0 run2_10Cuts = true := by decide +kernel

def run2_11Hard : List Nat := []

def run2_11Cuts : Marks := [([], []),
  ([], [(2743229, 1081809199, 15), (2773530, 1080964112, 7), (2794110, 1080417439, 2)]),
  ([], []),
  ([(7, .cols (.cols .cell .cell) .cell)], [])]

theorem run2_11Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 12 33 10 14 5 4096 9 3 0 4 630783 708607 [(0, 10), (0, 11), (0, 12)]
  [(12, 19)] run2_11Hard run2_11Cuts 0 4 = true := by decide +kernel

theorem run2_11Table : hardAll true 66 0 run2_11Hard = true := by decide +kernel

theorem run2_11Codes : codes true 66 0 run2_11Cuts = true := by decide +kernel

def run2_12Hard : List Nat := []

def run2_12Cuts : Marks := [([], []),
  ([], [(2819144, 1079778544, 15)]),
  ([], []),
  ([], [])]

theorem run2_12Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 12 33 10 14 5 4096 9 3 0 4 708607 786431 [(0, 12)] [(12, 19)]
  run2_12Hard run2_12Cuts 0 4 = true := by decide +kernel

theorem run2_12Table : hardAll true 66 0 run2_12Hard = true := by decide +kernel

theorem run2_12Codes : codes true 66 0 run2_12Cuts = true := by decide +kernel

def run2_13Hard : List Nat := []

def run2_13Cuts : Marks := [([], [(841956, 1076241391, 5)]),
  ([], [(2892557, 1078039815, 16)]),
  ([], []),
  ([], [])]

theorem run2_13Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 12 33 10 14 5 4096 9 3 0 4 786431 864255 [(0, 12)] [(12, 19)]
  run2_13Hard run2_13Cuts 0 4 = true := by decide +kernel

theorem run2_13Table : hardAll true 66 0 run2_13Hard = true := by decide +kernel

theorem run2_13Codes : codes true 66 0 run2_13Cuts = true := by decide +kernel

def run2_14Hard : List Nat := []

def run2_14Cuts : Marks := [([], []),
  ([], []),
  ([], [(5098610, 1076370114, 9), (5101709, 1076306950, 8)]),
  ([], [])]

theorem run2_14Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 12 33 10 14 5 4096 9 3 0 4 864255 942079 [(0, 12)] [(12, 19)]
  run2_14Hard run2_14Cuts 0 4 = true := by decide +kernel

theorem run2_14Table : hardAll true 66 0 run2_14Hard = true := by decide +kernel

theorem run2_14Codes : codes true 66 0 run2_14Cuts = true := by decide +kernel

def run2_15Hard : List Nat := []

def run2_15Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run2_15Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 12 33 10 14 5 4096 9 3 0 4 942079 1019903 [(0, 12)] [(12, 19)]
  run2_15Hard run2_15Cuts 0 4 = true := by decide +kernel

theorem run2_15Table : hardAll true 66 0 run2_15Hard = true := by decide +kernel

theorem run2_15Codes : codes true 66 0 run2_15Cuts = true := by decide +kernel

def run2_16Hard : List Nat := []

def run2_16Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run2_16Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 12 33 10 14 5 4096 9 3 0 4 1019903 1097727 [(0, 12)] [(12, 19)]
  run2_16Hard run2_16Cuts 0 4 = true := by decide +kernel

theorem run2_16Table : hardAll true 66 0 run2_16Hard = true := by decide +kernel

theorem run2_16Codes : codes true 66 0 run2_16Cuts = true := by decide +kernel

def run2_17Hard : List Nat := []

def run2_17Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [(7414902, 1071482773, 12)])]

theorem run2_17Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 12 33 10 14 5 4096 9 3 0 4 1097727 1175551 [(0, 12)] [(12, 19)]
  run2_17Hard run2_17Cuts 0 4 = true := by decide +kernel

theorem run2_17Table : hardAll true 66 0 run2_17Hard = true := by decide +kernel

theorem run2_17Codes : codes true 66 0 run2_17Cuts = true := by decide +kernel

def run2_18Hard : List Nat := []

def run2_18Cuts : Marks := [([], [(1201690, 1063542117, 12)]),
  ([], [(3302509, 1065802440, 11), (3309232, 1065525559, 10), (3313865, 1065314642, 8), (3319013, 1064887141, 7), (3328062, 1064131326, 5), (3350240,
  1062253403, 0)]),
  ([], [(5433190, 1065679536, 3)]),
  ([], [])]

theorem run2_18Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 12 33 10 14 5 4096 9 3 0 4 1175551 1253375 [(0, 12)] [(12, 19)]
  run2_18Hard run2_18Cuts 0 4 = true := by decide +kernel

theorem run2_18Table : hardAll true 66 0 run2_18Hard = true := by decide +kernel

theorem run2_18Codes : codes true 66 0 run2_18Cuts = true := by decide +kernel

def run2_19Hard : List Nat := []

def run2_19Cuts : Marks := [([(1, .cols .cell .cell), (11, .cols (.cols .cell (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell))) .cell)], [(1291565, 1054852013, 7),
  (1314604, 1050700312, 2), (1321894, 1049361394, 0)]),
  ([], [(3376441, 1059982109, 10), (3414231, 1056209183, 1), (3414240, 1056207529, 1)]),
  ([], [(5462402, 1063499953, 13)]),
  ([], [(7549438, 1065968290, 15)])]

theorem run2_19Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 12 33 10 14 5 4096 9 3 0 4 1253375 1323007 [(0, 6), (0, 7), (0, 8), (0,
  9), (0, 10), (0, 11), (0, 12)] [(12, 17)] run2_19Hard run2_19Cuts 0 4 = true := by decide +kernel

theorem run2_19Table : hardAll true 66 0 run2_19Hard = true := by decide +kernel

theorem run2_19Codes : codes true 66 0 run2_19Cuts = true := by decide +kernel

def run2_20Hard : List Nat := []

def run2_20Cuts : Marks := [([(1, .cols (.cols (.cols .cell (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell)) (.cols .cell .cell)) (.cols .cell (.cols (.cols (.cols
  .cell (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell .cell)))), (2, .cols (.cols (.cols .cell .cell) .cell) .cell), (3, .cols .cell (.cols
  .cell .cell)), (4, .cols .cell .cell), (5, .cols .cell (.cols .cell .cell)), (11, .cols .cell (.cols .cell (.cols (.cols (.cols (.cols .cell (.cols
  .cell .cell)) .cell) .cell) .cell)))], [(1329153, 1047454543, 9), (1343714, 1041972330, 5), (1344656, 1041613754, 5), (1354961, 1035129840, 3),
  (1358358, 1032495468, 2), (1361584, 1028163300, 1), (1362063, 1027414482, 1), (1363357, 1025388799, 1), (1365124, 1021821969, 0), (1365338,
  1021149326, 0), (1366097, 1018761822, 0)]),
  ([(2, .cols .cell .cell)], [(3431310, 1053032774, 8), (3450784, 1049317662, 3), (3456168, 1047967323, 2), (3458420, 1047087203, 1)]),
  ([], [(5546960, 1054555952, 3)]),
  ([], [(7642776, 1058084179, 4), (7652090, 1057176914, 1)])]

theorem run2_20Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 12 33 10 14 5 4096 9 3 0 4 1323007 1368063 [(0, 5), (0, 6), (0, 7), (0,
  8), (0, 9), (0, 10), (0, 11), (0, 12)] [(12, 11)] run2_20Hard run2_20Cuts 0 4 = true := by decide +kernel

theorem run2_20Table : hardAll true 66 0 run2_20Hard = true := by decide +kernel

theorem run2_20Codes : codes true 66 0 run2_20Cuts = true := by decide +kernel

def run2_21Hard : List Nat := []

def run2_21Cuts : Marks := [([(1, .cols (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols .cell .cell)) (.cols (.cols .cell
  .cell) (.cols (.cols (.cols .cell .cell) .cell) .cell))), (2, .cols (.cols (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)) (.cols
  (.cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell))) (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) (.cols
  (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell .cell) .cell))) (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols
  (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols .cell .cell)))) (.cols (.cols (.cols (.cols (.cols (.cols .cell
  .cell) .cell) .cell) (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols .cell .gone)))) (.cols .gone (.cols (.cols .gone (.cols .cell
  .cell)) (.cols .cell (.cols .cell .cell))))) (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)) (.cols .cell .cell)))) (.cols
  (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell))) (.cols (.cols
  .cell .cell) (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))))))))) (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols
  .cell .cell) .cell) .cell) .cell) .cell) (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell) .cell)) (.cols (.cols .cell .cell)
  (.cols .cell (.cols .cell .cell)))) (.cols .cell .cell)) (.cols (.cols (.cols .cell (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell)
  .cell) .cell)) .cell) (.cols .cell .cell))))], [(1368859, 1003522307, 1), (1369139, 999980975, 1), (1369473, 993264875, 1), (1369482, 993037045, 1),
  (1369557, 991138334, 1), (1369645, 987964708, 1), (1369659, 987255708, 1), (1369745, 982900069, 1), (1369747, 982798769, 1), (1369786, 980179533,
  1), (1369793, 979470377, 1), (1369874, 969449182, 1), (1369886, 967017440, 1), (1369890, 966206850, 1), (1369901, 963265475, 1), (1369908,
  960428333, 1), (1369910, 959617714, 1), (1369911, 959212404, 1), (1369918, 956375216, 1), (1369919, 955638491, 1), (1369923, 952395956, 1),
  (1369931, 943908948, 1), (1369932, 942287654, 1), (1369933, 940666358, 1), (1369934, 938566021, 1), (1369935, 935323417, 1), (1369936, 932080808,
  1), (1369937, 926540899, 1), (1369938, 917364442, 1), (1369939, 3040893248, 1), (1369940, 3067999550, 1), (1369941, 3075600309, 1), (1369942,
  3080352362, 1), (1369943, 3083595007, 1), (1369944, 3086837658, 1), (1369945, 3088544028, 1), (1369947, 3091786692, 1), (1369951, 3096834200, 1),
  (1369953, 3098455547, 1), (1369959, 3103319620, 1), (1369962, 3104768316, 1), (1369966, 3106389694, 1), (1369971, 3108416431, 1), (1369974,
  3109632481, 1), (1369992, 3114551236, 1), (1370046, 3123029335, 1), (1370048, 3123232035, 1), (1370052, 3123637434, 1), (1370134, 3130449744, 1),
  (1370401, 3140662024, 1), (1370479, 3142639576, 1), (1370516, 3143577733, 1), (1371023, 3151083292, 1), (1371630, 3156452754, 1), (1371970,
  3158612468, 1), (1372301, 3160716145, 0), (1372665, 3162768029, 0), (1373287, 3164747266, 0), (1373942, 3166833654, 0), (1374210, 3167687957, 0),
  (1375691, 3171654724, 0)]),
  ([], []),
  ([], [(5568284, 1050360284, 0)]),
  ([], [(7664960, 1054838849, 0)])]

theorem run2_21Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 12 33 10 14 5 4096 9 3 0 4 1368063 1376255 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 12)] [(12, 2)] run2_21Hard run2_21Cuts 0 4 = true := by decide +kernel

theorem run2_21Table : hardAll true 66 0 run2_21Hard = true := by decide +kernel

theorem run2_21Codes : codes true 66 0 run2_21Cuts = true := by decide +kernel

def run2_22Hard : List Nat := [1385392, 1389094]

def run2_22Cuts : Marks := [([(1, .cols (.cols .cell .cell) .cell), (2, .cols .cell (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell)), (3, .cols .cell .cell), (4,
  .cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols .cell .cell)) .cell), (5, .cols (.cols (.cols .cell .cell) .cell) .cell)],
  [(1378955, 3176884577, 4)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))), (2, .cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)), (5, .cols .cell
  (.cols (.cols (.cols .cell .cell) .cell) .cell))], [(3485641, 1032205642, 2), (3487574, 1029444205, 1), (3488273, 1028295935, 1), (3491292,
  1023231179, 0), (3493417, 1016196087, 0)]),
  ([(3, .cols .cell .cell)], [(5589869, 1043352370, 0)]),
  ([], [(7684214, 1050923079, 0)])]

theorem run2_22Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 12 33 10 14 5 4096 9 3 0 4 1376255 1396735 [(0, 7), (0, 8), (0, 9), (0,
  10), (0, 11), (0, 12)] [(12, 5)] run2_22Hard run2_22Cuts 0 4 = true := by decide +kernel

theorem run2_22Table : hardAll true 66 0 run2_22Hard = true := by decide +kernel

theorem run2_22Codes : codes true 66 0 run2_22Cuts = true := by decide +kernel

def run2_23Hard : List Nat := []

def run2_23Cuts : Marks := [([], []),
  ([(1, .cols (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)))) (.cols (.cols (.cols
  (.cols (.cols (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))) (.cols (.cols .cell .cell) .cell)) (.cols .cell (.cols (.cols (.cols
  .cell .cell) .cell) .cell))) (.cols (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols .cell .cell)))
  (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell
  (.cols (.cols .cell .cell) .cell)))) (.cols (.cols (.cols (.cols .cell .gone) .gone) (.cols (.cols .gone (.cols .gone .cell)) (.cols .cell .cell)))
  (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols (.cols .cell (.cols .cell .cell)) .cell))))) (.cols (.cols (.cols (.cols (.cols .cell
  .cell) (.cols .cell (.cols .cell .cell))) (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols .cell (.cols (.cols .cell .cell) (.cols .cell
  .cell)))) (.cols (.cols (.cols .cell .cell) .cell) .cell)))) (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols
  .cell .cell)) .cell) (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell (.cols (.cols .cell .cell) .cell))) (.cols (.cols .cell .cell) (.cols
  .cell (.cols .cell (.cols .cell .cell)))))) (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) (.cols (.cols (.cols .cell .cell)
  .cell) (.cols .cell .cell)))))], [(3494099, 1012843874, 0), (3494484, 1010286082, 0), (3495210, 1004283302, 0), (3495407, 1001661056, 0), (3495592,
  999197715, 0), (3495817, 994157016, 0), (3496088, 984012965, 0), (3496112, 982733344, 0), (3496179, 976854424, 0), (3496193, 975361305, 0),
  (3496221, 971671390, 0), (3496254, 964573617, 0), (3496265, 959880354, 0), (3496276, 954072687, 0), (3496277, 953219341, 0), (3496283, 948099234,
  0), (3496287, 941458893, 0), (3496288, 939752168, 0), (3496289, 936566783, 0), (3496290, 933153321, 0), (3496291, 928344217, 0), (3496292,
  920287656, 0), (3496293, 883040375, 0), (3496294, 3066443186, 0), (3496295, 3075163841, 0), (3496296, 3080304987, 0), (3496297, 3083718491, 0),
  (3496298, 3087069873, 0), (3496302, 3093896923, 0), (3496305, 3097206797, 0), (3496308, 3099766971, 0), (3496318, 3106042969, 0), (3496330,
  3111163474, 0), (3496352, 3116362456, 0), (3496353, 3116575821, 0), (3496422, 3125930545, 0), (3496456, 3129254543, 0), (3496529, 3133149415, 0),
  (3496559, 3134750191, 0), (3496594, 3136617871, 0), (3496850, 3143810755, 0), (3497373, 3151753076, 0), (3497474, 3153102487, 0)]),
  ([], [(5594230, 1041536496, 0)]),
  ([], [])]

theorem run2_23Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 12 33 10 14 5 4096 9 3 0 4 1396735 1400831 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 10), (0, 12)] [(12, 1)] run2_23Hard run2_23Cuts 0 4 = true := by decide +kernel

theorem run2_23Table : hardAll true 66 0 run2_23Hard = true := by decide +kernel

theorem run2_23Codes : codes true 66 0 run2_23Cuts = true := by decide +kernel

def run2_24Hard : List Nat := [3501974]

def run2_24Cuts : Marks := [([(2, .cols .cell .cell)], [(1402097, 3192356110, 4)]),
  ([(1, .cols .cell (.cols (.cols .cell .cell) .cell)), (2, .cols .cell .cell), (3, .cols .cell (.cols .cell .cell)), (4, .cols (.cols .cell .cell)
  .cell), (5, .cols (.cols (.cols (.cols .cell .cell) (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)))) (.cols (.cols .cell
  .cell) .cell)) (.cols .cell (.cols .cell (.cols .cell .cell))))], [(3498211, 3158536541, 4), (3499318, 3164227184, 4), (3502996, 3173743907, 3),
  (3504951, 3177047287, 3), (3510490, 3182876519, 1), (3516920, 3188038969, 0)]),
  ([(1, .cols (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell)) (.cols .cell (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell)
  .cell) (.cols .cell (.cols (.cols .cell .cell) .cell))))), (2, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell), (3, .cols .cell (.cols
  .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))))))), (5, .cols .cell (.cols (.cols (.cols .cell (.cols
  (.cols (.cols (.cols (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)) .cell) .cell) .cell) .cell)) .cell) (.cols .cell .cell)))],
  [(5595198, 1041131546, 4), (5607785, 1031032700, 1), (5610612, 1026176672, 1), (5611255, 1025068611, 1), (5611613, 1024451105, 0), (5613734,
  1018158120, 0), (5614360, 1015987975, 0), (5614703, 1014574068, 0), (5615144, 1011511399, 0), (5615422, 1009579426, 0), (5615442, 1009440395, 0),
  (5615465, 1009280504, 0), (5615540, 1008759073, 0), (5615591, 1008404457, 0)]),
  ([(4, .cols .cell .cell), (5, .cols .cell .cell)], [(7697996, 1047504431, 3), (7702335, 1045659754, 2), (7704886, 1044568403, 1), (7707379,
  1043496905, 1), (7711559, 1041689149, 0)])]

theorem run2_24Sweep : Plane.slim ⟨100, 680, 246, 134, 10, 21, 820, byParts⟩ 5 12 33 10 14 5 4096 9 3 0 4 1400831 1421311 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12)] [(12, 5)] run2_24Hard run2_24Cuts 0 4 = true := by decide +kernel

theorem run2_24Table : hardAll true 66 0 run2_24Hard = true := by decide +kernel

theorem run2_24Codes : codes true 66 0 run2_24Cuts = true := by decide +kernel

end AsIf.Digamma
