import AsIf.MathCore.DigammaCodes
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run14, run15. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run14_18Hard : List Nat := []

def run14_18Cuts : Marks := [([(17, .cols .cell .cell)], []),
  ([], []),
  ([], [(6857832, 1097374102, 12)]),
  ([], []),
  ([], []),
  ([], [(7778381, 1099173586, 17)]),
  ([], []),
  ([], [])]

theorem run14_18Sweep : Plane.slim ⟨100, 272, 246, 134, 10, 9, 412, byParts⟩ 7 4 33 10 6 7 261647 0 14 9 16384 71 239 [(9, 1), (9, 2), (9, 3), (9, 4)]
  [(2, 4), (3, 11), (4, 4)] run14_18Hard run14_18Cuts 24 32 = true := by decide +kernel

theorem run14_18Table : hardAll true 78 0 run14_18Hard = true := by decide +kernel

theorem run14_18Codes : codes true 78 0 run14_18Cuts = true := by decide +kernel

def run14_19Hard : List Nat := []

def run14_19Cuts : Marks := [([], [(6403475, 1086946012, 1)]),
  ([], []),
  ([], [(6982040, 1086479328, 0)]),
  ([], []),
  ([(6, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run14_19Sweep : Plane.slim ⟨100, 272, 246, 134, 10, 9, 412, byParts⟩ 7 4 33 10 6 7 261647 0 14 9 16384 239 415 [(9, 2), (9, 3), (9, 4)] [(4,
  6), (3, 10)] run14_19Hard run14_19Cuts 24 32 = true := by decide +kernel

theorem run14_19Table : hardAll true 78 0 run14_19Hard = true := by decide +kernel

theorem run14_19Codes : codes true 78 0 run14_19Cuts = true := by decide +kernel

def run14_20Hard : List Nat := []

def run14_20Cuts : Marks := [([(1, .cols .cell (.cols .cell .cell)), (2, .cols .cell .cell), (6, .cols .cell .cell)], [(6538677, 1081889618, 6)]),
  ([(1, .cols .cell (.cols .cell .cell))], [(6773196, 1061767010, 0), (6815694, 1053008258, 0)]),
  ([(1, .cols .cell .cell)], [(6998990, 1053410349, 0), (7009722, 1079834442, 5), (7011787, 1065255852, 0), (7044044, 1062064066, 0)]),
  ([(3, .cols .cell (.cols .cell .cell))], [(7133643, 1065370647, 0)]),
  ([(1, .cols .cell .cell)], [(7522738, 1082736818, 7)]),
  ([(1, .cols .cell .cell)], [(7725486, 1083491481, 8)]),
  ([], [(7995339, 1065823855, 0), (8121806, 1055773533, 0)]),
  ([(1, .cols .cell .cell), (2, .cols .cell .cell), (7, .cols .cell (.cols .cell .cell))], [(8176572, 1079182611, 4)])]

theorem run14_20Sweep : Plane.slim ⟨100, 272, 246, 134, 10, 9, 412, byParts⟩ 7 3 33 10 6 7 261647 0 14 9 16384 415 463 [(9, 0), (9, 1), (9, 2), (9,
  3)] [(3, 1), (2, 10)] run14_20Hard run14_20Cuts 24 32 = true := by decide +kernel

theorem run14_20Table : hardAll true 78 0 run14_20Hard = true := by decide +kernel

theorem run14_20Codes : codes true 78 0 run14_20Cuts = true := by decide +kernel

def run14_21Hard : List Nat := [7453648, 7669712, 7718352, 7718864, 7720400, 7729104]

def run14_21Cuts : Marks := [([(11, .cols (.cols (.rows (.rows .cell .cell) .cell) .cell) (.cols .cell .cell))], [(6360528, 3182712401, 10), (6453712, 3181867104, 10)]),
  ([(11, .cols (.cols .cell (.rows .cell .cell)) (.cols .cell .cell))], [(6642639, 1042208651, 10), (6755288, 3222262054, 7), (6808547, 3236262317,
  1)]),
  ([(8, .cols .cell .cell), (10, .cols .cell .cell), (11, .cols (.cols .cell (.rows .cell .cell)) (.cols .cell .cell))], []),
  ([(11, .cols (.cols .cell (.rows .cell (.rows (.rows (.rows .cell (.rows (.rows (.rows .cell .cell) .cell) .cell)) .cell) .cell))) (.cols .cell
  .cell))], [(7160272, 3171968115, 10), (7222231, 3220370440, 7), (7260112, 3169606212, 10), (7266259, 3208796318, 9)]),
  ([(9, .cols .cell .cell), (11, .cols (.cols .cell (.rows (.rows .cell (.rows .cell (.rows .cell (.rows .cell .cell)))) (.rows (.rows (.rows .cell
  .cell) .cell) (.rows .cell (.rows .cell (.rows (.rows .cell (.rows .cell (.rows (.rows .cell .cell) .cell))) .cell)))))) (.cols .cell .cell))],
  [(7356887, 3220298393, 7), (7426512, 3163927648, 10), (7493071, 1045901927, 10), (7519698, 3204087058, 10), (7564241, 3195595938, 10), (7579088,
  3155040998, 10)]),
  ([(10, .cols .cell .cell), (11, .cols (.cols .cell (.rows (.rows (.rows .cell (.rows (.rows .cell (.rows .cell .cell)) (.rows (.rows .cell .cell)
  (.rows .cell .cell)))) (.rows (.rows (.rows (.rows .cell .cell) .cell) (.rows (.rows (.rows .cell (.rows (.rows .cell .cell) .cell)) (.rows .cell
  .cell)) (.rows .cell .cell))) (.rows (.rows (.rows (.rows .cell (.rows .cell .cell)) (.rows .cell .cell)) (.rows (.rows (.rows .cell .cell) (.rows
  .cell .cell)) (.rows (.rows .cell .gone) .gone))) (.rows (.rows .gone (.rows (.rows .gone (.rows .cell .cell)) (.rows .cell .cell))) (.rows (.rows
  (.rows .cell (.rows .cell .cell)) (.rows .cell .cell)) (.rows .cell .cell)))))) (.rows (.rows (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell)
  (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell) .cell)) (.rows (.rows .cell (.rows .cell (.rows .cell (.rows (.rows .cell .cell) .cell))))
  (.rows (.rows (.rows .cell .cell) .cell) .cell))) (.rows (.rows .cell .cell) (.rows (.rows .cell (.rows .cell (.rows (.rows (.rows .cell .cell)
  .cell) .cell))) .cell))))) (.cols (.rows .cell .cell) .cell))], [(7607760, 3152112830, 10), (7623632, 3149983134, 10), (7644624, 3147169677, 10),
  (7646160, 3146963960, 10), (7648208, 3146689700, 10), (7649744, 3146484027, 10), (7668688, 3142170048, 10), (7674832, 3140527007, 10), (7676880,
  3139979465, 10), (7686608, 3137379599, 10), (7689680, 3135778437, 10), (7692752, 3134137384, 10), (7702992, 3128388150, 10), (7703504, 3127841541,
  10), (7705552, 3125655278, 10), (7706064, 3125108756, 10), (7707088, 3124015765, 10), (7710672, 3119819505, 10), (7711696, 3117634146, 10),
  (7712208, 3116541519, 10), (7713232, 3114356370, 10), (7714256, 3112169150, 10), (7714768, 3109984243, 10), (7715280, 3107799406, 10), (7715792,
  3105614638, 10), (7716304, 3103074920, 10), (7716816, 3098705663, 10), (7717328, 3093276736, 10), (7717840, 3082069810, 10), (7719376, 949670381,
  10), (7719888, 954038806, 10), (7720912, 959538275, 10), (7721424, 961722279, 10), (7721936, 963906213, 10), (7723984, 968665588, 10), (7725520,
  971940866, 10), (7728080, 975238748, 10), (7731664, 979058690, 10), (7749584, 989806405, 10), (7750096, 989967332, 10), (7761360, 992963910, 10),
  (7772112, 995822330, 10), (7779280, 997726887, 10), (7781329, 3194688885, 10), (7802832, 1001111564, 10)]),
  ([(9, .cols .cell .cell), (11, .cols (.cols .cell (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell) (.rows .cell .cell))) (.cols .cell .cell))],
  [(7910864, 1011012541, 10), (7918032, 1011484627, 10), (7934932, 3212542379, 9), (7944656, 1013236278, 10), (7968208, 1014783437, 10), (8015313,
  3193724773, 10), (8042960, 1017350420, 10), (8049616, 1017567844, 10), (8091088, 1018920590, 10), (8098770, 3202887380, 10)]),
  ([(9, .cols .cell .cell), (10, .cols .cell .cell), (11, .cols (.cols (.rows (.rows .cell (.rows .cell .cell)) .cell) (.rows (.rows .cell (.rows .cell
  (.rows .cell (.rows .cell .cell)))) (.rows (.rows (.rows .cell .cell) .cell) .cell))) (.cols .cell .cell))], [(8317392, 1024826479, 10), (8356816,
  1025459197, 10), (8359376, 1025500231, 10)])]

theorem run14_21Sweep : Plane.slim ⟨100, 272, 246, 134, 10, 9, 412, byParts⟩ 7 1 33 10 6 7 261647 0 14 9 16384 463 487 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (9, 1)] [(2, 1), (1, 10)] run14_21Hard run14_21Cuts 24 32 = true := by decide +kernel

theorem run14_21Table : hardAll true 78 0 run14_21Hard = true := by decide +kernel

theorem run14_21Codes1 : codes true 78 0 (someMarks 0 10 run14_21Cuts) = true := by decide +kernel

theorem run14_21Codes2 : codes true 78 0 (someMarks 10 45 run14_21Cuts) = true := by decide +kernel

theorem run14_21Codes : codes true 78 0 run14_21Cuts = true := codes_whole (codes_join run14_21Codes1 run14_21Codes2) (by decide +kernel)

def run14_22Hard : List Nat := []

def run14_22Cuts : Marks := [([], [(6373355, 3244269617, 20)]),
  ([(23, .cols .cell .cell)], []),
  ([], []),
  ([], [(7215088, 3249312847, 15)]),
  ([], []),
  ([], []),
  ([], [(8002042, 3264599932, 5)]),
  ([], [])]

theorem run14_22Sweep : Plane.slim ⟨100, 272, 246, 134, 10, 9, 412, byParts⟩ 7 1 33 10 6 7 261647 0 14 9 16384 487 512 [(9, 0), (9, 1)] [(1, 2), (0,
  21)] run14_22Hard run14_22Cuts 24 32 = true := by decide +kernel

theorem run14_22Table : hardAll true 78 0 run14_22Hard = true := by decide +kernel

theorem run14_22Codes : codes true 78 0 run14_22Cuts = true := by decide +kernel

def run15_0Hard : List Nat := []

def run15_0Cuts : Marks := [([], []),
  ([], []),
  ([], [(619025, 1103787793, 10)]),
  ([], []),
  ([], []),
  ([], [(1330179, 1119858089, 23)]),
  ([], []),
  ([], [])]

theorem run15_0Sweep : Plane.slim ⟨100, 238, 282, 152, 11, 8, 378, byParts⟩ 8 2 33 11 7 8 261895 0 15 10 32768 1 47 [(10, 0), (10, 1), (10, 2)] [(0,
  14), (1, 8), (2, 4)] run15_0Hard run15_0Cuts 0 8 = true := by decide +kernel

theorem run15_0Table : hardAll true 79 0 run15_0Hard = true := by decide +kernel

theorem run15_0Codes : codes true 79 0 run15_0Cuts = true := by decide +kernel

def run15_1Hard : List Nat := []

def run15_1Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(10, .cols .cell .cell)], [(1519695, 1095467368, 4)]),
  ([], []),
  ([], [])]

theorem run15_1Sweep : Plane.slim ⟨100, 238, 282, 152, 11, 8, 378, byParts⟩ 8 3 33 11 7 8 261895 0 15 10 32768 47 119 [(10, 1), (10, 2), (10, 3)] [(2,
  4), (3, 7)] run15_1Hard run15_1Cuts 0 8 = true := by decide +kernel

theorem run15_1Table : hardAll true 79 0 run15_1Hard = true := by decide +kernel

theorem run15_1Codes : codes true 79 0 run15_1Cuts = true := by decide +kernel

def run15_2Hard : List Nat := [316074]

def run15_2Cuts : Marks := [([], []),
  ([], []),
  ([], [(604286, 1093186517, 10)]),
  ([], []),
  ([], []),
  ([], [(1338789, 1091580172, 5)]),
  ([], []),
  ([], [])]

theorem run15_2Sweep : Plane.slim ⟨100, 238, 282, 152, 11, 8, 378, byParts⟩ 8 3 33 11 7 8 261895 0 15 10 32768 119 199 [(10, 2), (10, 3)] [(3, 9), (2,
  2)] run15_2Hard run15_2Cuts 0 8 = true := by decide +kernel

theorem run15_2Table : hardAll true 79 0 run15_2Hard = true := by decide +kernel

theorem run15_2Codes : codes true 79 0 run15_2Cuts = true := by decide +kernel

def run15_3Hard : List Nat := []

def run15_3Cuts : Marks := [([(2, .cols .cell .cell), (3, .cols .cell (.rows (.rows .cell .cell) .cell)), (8, .cols (.cols .cell .cell) .cell)], [(170472, 1031368676, 2),
  (244968, 1032746854, 2)]),
  ([(2, .cols .cell .cell), (3, .cols (.rows (.rows .cell .cell) .cell) (.rows (.rows .cell .cell) .cell)), (4, .cols .cell .cell)], [(350951,
  1057325619, 2), (375017, 3200835166, 1), (506856, 1036757583, 2)]),
  ([(1, .cols .cell .cell), (2, .cols .cell .cell), (3, .cols .cell (.rows .cell .cell))], [(575464, 1037788777, 2), (582376, 1037892228, 2), (734952,
  1040155739, 2)]),
  ([(2, .cols .cell .cell), (3, .cols .cell (.rows (.rows .cell .cell) .cell)), (4, .cols .cell (.rows .cell (.rows .cell .cell))), (5, .cols .cell
  .cell)], [(951523, 1073963898, 4), (1036772, 1071507010, 4)]),
  ([(1, .cols .cell (.rows .cell (.rows .cell .cell))), (2, .cols .cell .cell), (3, .cols .cell .cell), (4, .cols .cell (.rows .cell .cell)), (8, .cols
  (.cols .cell .cell) .cell)], [(1082855, 1058674885, 2), (1094376, 1042764546, 2), (1228263, 1058930492, 2), (1251049, 3197638282, 1)]),
  ([(1, .cols .cell (.rows (.rows (.rows .cell .cell) .cell) .cell)), (2, .cols .cell .cell), (3, .cols .cell .cell)], [(1398244, 1071822701, 4),
  (1438693, 1068906409, 3)]),
  ([(1, .cols .cell .cell), (2, .cols (.rows .cell .cell) .cell), (3, .cols .cell .cell)], [(1624039, 1059607109, 2), (1674215, 1059690973, 2),
  (1676776, 1046764396, 2), (1694185, 3196130205, 1), (1713376, 1077930264, 6), (1730793, 3195957551, 1), (1811177, 3195426580, 1)]),
  ([(2, .cols .cell .cell), (3, .cols .cell .cell), (8, .cols (.cols .cell .cell) .cell)], [(1912038, 1066131808, 3)])]

theorem run15_3Sweep : Plane.slim ⟨100, 238, 282, 152, 11, 8, 378, byParts⟩ 8 2 33 11 7 8 261895 0 15 10 32768 199 237 [(7, 0), (8, 0), (9, 0), (10,
  0), (10, 1), (10, 2)] [(2, 6), (1, 7)] run15_3Hard run15_3Cuts 0 8 = true := by decide +kernel

theorem run15_3Table : hardAll true 79 0 run15_3Hard = true := by decide +kernel

theorem run15_3Codes : codes true 79 0 run15_3Cuts = true := by decide +kernel

def run15_4Hard : List Nat := [1498351]

def run15_4Cuts : Marks := [([], []),
  ([], []),
  ([(16, .cols .cell .cell)], [(559853, 3224441646, 16), (610541, 3224417956, 16), (699897, 3251636309, 6)]),
  ([(16, .cols .cell .cell)], []),
  ([], [(1198836, 3240779418, 11)]),
  ([], []),
  ([(16, .cols .cell .cell), (17, .cols .cell .cell)], [(1618161, 3234437229, 14)]),
  ([], [(1902573, 3223855267, 16)])]

theorem run15_4Sweep : Plane.slim ⟨100, 238, 282, 152, 11, 8, 378, byParts⟩ 8 1 33 11 7 8 261895 0 15 10 32768 237 256 [(10, 0), (10, 1)] [(1, 2), (0,
  15)] run15_4Hard run15_4Cuts 0 8 = true := by decide +kernel

theorem run15_4Table : hardAll true 79 0 run15_4Hard = true := by decide +kernel

theorem run15_4Codes : codes true 79 0 run15_4Cuts = true := by decide +kernel

def run15_5Hard : List Nat := []

def run15_5Cuts : Marks := [([], [(2147084, 1107193501, 14)]),
  ([], []),
  ([], []),
  ([], [(2946823, 1111275525, 19), (3101717, 1102384334, 8)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run15_5Sweep : Plane.slim ⟨100, 238, 282, 152, 11, 8, 378, byParts⟩ 8 2 33 11 7 8 261895 0 15 10 32768 1 47 [(10, 0), (10, 1), (10, 2)] [(0,
  14), (1, 8), (2, 4)] run15_5Hard run15_5Cuts 8 16 = true := by decide +kernel

theorem run15_5Table : hardAll true 79 0 run15_5Hard = true := by decide +kernel

theorem run15_5Codes : codes true 79 0 run15_5Cuts = true := by decide +kernel

def run15_6Hard : List Nat := []

def run15_6Cuts : Marks := [([], []),
  ([], []),
  ([], [(2747213, 1095710804, 5)]),
  ([], []),
  ([], [(3338831, 1095644113, 4)]),
  ([], []),
  ([(11, .cols .cell .cell)], []),
  ([], [])]

theorem run15_6Sweep : Plane.slim ⟨100, 238, 282, 152, 11, 8, 378, byParts⟩ 8 3 33 11 7 8 261895 0 15 10 32768 47 119 [(10, 1), (10, 2), (10, 3)] [(2,
  4), (3, 7)] run15_6Hard run15_6Cuts 8 16 = true := by decide +kernel

theorem run15_6Table : hardAll true 79 0 run15_6Hard = true := by decide +kernel

theorem run15_6Codes : codes true 79 0 run15_6Cuts = true := by decide +kernel

end AsIf.Digamma
