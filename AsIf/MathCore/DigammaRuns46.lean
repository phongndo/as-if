import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run14. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run14_6Hard : List Nat := []

def run14_6Cuts : Marks := [([], []),
  ([(16, .cols .cell .cell)], [(2360333, 1111819043, 24)]),
  ([], []),
  ([], [(2973699, 1127524263, 34)]),
  ([], []),
  ([], [(3580945, 1109411210, 20)]),
  ([], [(3905546, 1114956644, 27)]),
  ([(16, .cols .cell .cell)], [])]

theorem run14_6Sweep : Plane.slim ⟨100, 272, 246, 134, 10, 9, 412, byParts⟩ 7 2 33 10 6 7 261647 0 14 9 16384 1 67 [(9, 0), (9, 1), (9, 2)] [(0, 20),
  (1, 11), (2, 6)] run14_6Hard run14_6Cuts 8 16 = true := by decide +kernel

theorem run14_6Table : hardAll true 78 0 run14_6Hard = true := by decide +kernel

theorem run14_6Codes : codes true 78 0 run14_6Cuts = true := by decide +kernel

def run14_7Hard : List Nat := []

def run14_7Cuts : Marks := [([], []),
  ([], [(2428021, 1096344309, 10)]),
  ([], []),
  ([], []),
  ([(16, .cols (.cols .cell .cell) .cell)], [(3303579, 1095004482, 5)]),
  ([], [(3495557, 1095769179, 8)]),
  ([], []),
  ([], [])]

theorem run14_7Sweep : Plane.slim ⟨100, 272, 246, 134, 10, 9, 412, byParts⟩ 7 4 33 10 6 7 261647 0 14 9 16384 67 223 [(9, 0), (9, 1), (9, 2), (9, 3),
  (9, 4)] [(2, 5), (3, 11), (4, 3)] run14_7Hard run14_7Cuts 8 16 = true := by decide +kernel

theorem run14_7Table : hardAll true 78 0 run14_7Hard = true := by decide +kernel

theorem run14_7Codes : codes true 78 0 run14_7Cuts = true := by decide +kernel

def run14_8Hard : List Nat := []

def run14_8Cuts : Marks := [([], [(2131775, 1091202461, 9)]),
  ([], []),
  ([], [(2638230, 1086006965, 0), (2748150, 1092805426, 14)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3794681, 1092838795, 14), (3928825, 1092850277, 14)]),
  ([], [])]

theorem run14_8Sweep : Plane.slim ⟨100, 272, 246, 134, 10, 9, 412, byParts⟩ 7 4 33 10 6 7 261647 0 14 9 16384 223 407 [(9, 3), (9, 4)] [(4, 7), (3,
  9)] run14_8Hard run14_8Cuts 8 16 = true := by decide +kernel

theorem run14_8Table : hardAll true 78 0 run14_8Hard = true := by decide +kernel

theorem run14_8Codes : codes true 78 0 run14_8Cuts = true := by decide +kernel

def run14_9Hard : List Nat := [2150350, 2376142]

def run14_9Cuts : Marks := [([(2, .cols .cell .cell), (5, .cols (.cols .cell .cell) (.cols .cell .cell)), (6, .cols (.cols .cell .cell) (.cols .cell (.rows (.rows (.rows (.rows
  .cell .cell) (.rows .cell (.rows .cell (.rows .cell .cell)))) (.rows (.rows (.rows .cell .cell) .cell) .cell)) (.rows .cell (.rows (.rows .cell
  .cell) (.rows .cell .cell)))))), (7, .cols .cell (.cols .cell .cell))], [(2226101, 1080459600, 11), (2254775, 1079630247, 10), (2275790, 1021360002,
  5), (2321358, 1023529618, 5)]),
  ([(5, .cols (.cols .cell .cell) (.cols .cell .cell)), (6, .cols .cell (.cols .cell (.rows (.rows (.rows .cell .cell) .cell) .cell))), (7, .cols .cell
  .cell)], [(2481614, 1027516438, 5), (2538959, 3190269293, 4), (2551246, 1029230447, 5), (2617807, 3189786817, 4)]),
  ([(5, .cols (.cols .cell .cell) (.cols .cell .cell)), (6, .cols .cell (.cols .cell (.rows (.rows (.rows .cell .cell) .cell) .cell)))], [(2658766,
  1031827274, 5), (2756051, 3213667165, 3)]),
  ([(5, .cols (.cols (.rows (.rows .cell .cell) (.rows .cell .cell)) .cell) (.cols .cell .cell)), (6, .cols .cell (.cols .cell (.rows .cell .cell)))],
  [(2936270, 1035157026, 5), (2977742, 1035647625, 5)]),
  ([(5, .cols (.cols .cell .cell) .cell), (6, .cols .cell (.cols .cell .cell)), (12, .cols .cell .cell)], [(3212238, 1038388396, 5), (3248591,
  3184423012, 4), (3290062, 1039285767, 5)]),
  ([(5, .cols (.cols .cell .cell) (.cols .cell .cell)), (6, .cols .cell (.cols .cell .cell)), (7, .cols .cell .cell)], [(3493849, 3224683160, 0),
  (3561422, 1041278015, 5)]),
  ([(5, .cols (.cols (.rows (.rows .cell (.rows .cell .cell)) .cell) .cell) .cell), (7, .cols .cell (.cols .cell .cell))], [(3803090, 3208731760, 4),
  (3846607, 3176112181, 4), (3897781, 1081073009, 11)]),
  ([(4, .cols .cell .cell), (5, .cols (.cols (.rows .cell (.rows .cell (.rows .cell .cell))) (.rows .cell (.rows .cell (.rows (.rows .cell .cell)
  .cell)))) (.cols .cell .cell)), (6, .cols .cell (.cols .cell .cell))], [(3971023, 3173396387, 4), (4050379, 1061673018, 5), (4069327, 3171269839,
  4), (4156879, 3167886101, 4)])]

theorem run14_9Sweep : Plane.slim ⟨100, 272, 246, 134, 10, 9, 412, byParts⟩ 7 3 33 10 6 7 261647 0 14 9 16384 407 475 [(3, 0), (4, 0), (5, 0), (6, 0),
  (7, 0), (8, 0), (9, 0), (9, 1), (9, 2), (9, 3)] [(3, 2), (2, 11), (1, 4)] run14_9Hard run14_9Cuts 8 16 = true := by decide +kernel

theorem run14_9Table : hardAll true 78 0 run14_9Hard = true := by decide +kernel

theorem run14_9Codes : codes true 78 0 run14_9Cuts = true := by decide +kernel

def run14_10Hard : List Nat := []

def run14_10Cuts : Marks := [([], []),
  ([], [(2569202, 3251901649, 13)]),
  ([], [(2681331, 3253374606, 12)]),
  ([], [(3019247, 3248486783, 16)]),
  ([], []),
  ([], [(3443163, 3227731997, 28)]),
  ([(25, .cols .cell .cell)], []),
  ([], [(4017115, 3227533319, 28)])]

theorem run14_10Sweep : Plane.slim ⟨100, 272, 246, 134, 10, 9, 412, byParts⟩ 7 1 33 10 6 7 261647 0 14 9 16384 475 512 [(9, 0), (9, 1)] [(1, 8), (0,
  21)] run14_10Hard run14_10Cuts 8 16 = true := by decide +kernel

theorem run14_10Table : hardAll true 78 0 run14_10Hard = true := by decide +kernel

theorem run14_10Codes : codes true 78 0 run14_10Cuts = true := by decide +kernel

def run14_11Hard : List Nat := []

def run14_11Cuts : Marks := [([], []),
  ([], [(4502553, 1106485108, 15)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(6175251, 1108628189, 19)])]

theorem run14_11Sweep : Plane.slim ⟨100, 272, 246, 134, 10, 9, 412, byParts⟩ 7 2 33 10 6 7 261647 0 14 9 16384 1 71 [(9, 0), (9, 1), (9, 2)] [(0, 20),
  (1, 11), (2, 7)] run14_11Hard run14_11Cuts 16 24 = true := by decide +kernel

theorem run14_11Table : hardAll true 78 0 run14_11Hard = true := by decide +kernel

theorem run14_11Codes : codes true 78 0 run14_11Cuts = true := by decide +kernel

def run14_12Hard : List Nat := []

def run14_12Cuts : Marks := [([], [(4391003, 1098020744, 13)]),
  ([], []),
  ([(9, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(5970535, 1097368668, 11)]),
  ([], [])]

theorem run14_12Sweep : Plane.slim ⟨100, 272, 246, 134, 10, 9, 412, byParts⟩ 7 4 33 10 6 7 261647 0 14 9 16384 71 223 [(9, 1), (9, 2), (9, 3), (9, 4)]
  [(2, 4), (3, 11), (4, 3)] run14_12Hard run14_12Cuts 16 24 = true := by decide +kernel

theorem run14_12Table : hardAll true 78 0 run14_12Hard = true := by decide +kernel

theorem run14_12Codes : codes true 78 0 run14_12Cuts = true := by decide +kernel

def run14_13Hard : List Nat := []

def run14_13Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(5407973, 1093378410, 15), (5481218, 1092792735, 13)]),
  ([], []),
  ([], [(5916043, 1087668327, 1), (5928750, 1091911162, 11)]),
  ([], [])]

theorem run14_13Sweep : Plane.slim ⟨100, 272, 246, 134, 10, 9, 412, byParts⟩ 7 4 33 10 6 7 261647 0 14 9 16384 223 407 [(9, 3), (9, 4)] [(4, 7), (3,
  9)] run14_13Hard run14_13Cuts 16 24 = true := by decide +kernel

theorem run14_13Table : hardAll true 78 0 run14_13Hard = true := by decide +kernel

theorem run14_13Codes : codes true 78 0 run14_13Cuts = true := by decide +kernel

def run14_14Hard : List Nat := [5637579]

def run14_14Cuts : Marks := [([(1, .cols .cell (.cols .cell .cell)), (5, .cols .cell .cell)], [(4274619, 1078541660, 4), (4282830, 1045211634, 0), (4296124, 1078063156, 4),
  (4297149, 1077564240, 4), (4388273, 1082465097, 7)]),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols .cell (.cols .cell (.rows .cell .cell)))], [(4775883, 1062624057, 0), (4796347, 1078710997, 4)]),
  ([(1, .cols .cell (.cols .cell (.rows (.rows (.rows .cell .cell) .cell) .cell)))], [(4996557, 1055689459, 0), (5031371, 1062946532, 0)]),
  ([], []),
  ([(1, .cols .cell (.cols (.rows (.rows (.rows .cell (.rows .cell .cell)) .cell) (.rows .cell .cell)) .cell)), (6, .cols .cell .cell)], [(5565349,
  1084613129, 10), (5638606, 1050304519, 0)]),
  ([], [(5923269, 1073261891, 2)]),
  ([(1, .cols .cell (.cols .cell .cell))], [])]

theorem run14_14Sweep : Plane.slim ⟨100, 272, 246, 134, 10, 9, 412, byParts⟩ 7 3 33 10 6 7 261647 0 14 9 16384 407 463 [(5, 0), (6, 0), (7, 0), (8,
  0), (9, 0), (9, 1), (9, 2), (9, 3)] [(3, 2), (2, 10)] run14_14Hard run14_14Cuts 16 24 = true := by decide +kernel

theorem run14_14Table : hardAll true 78 0 run14_14Hard = true := by decide +kernel

theorem run14_14Codes : codes true 78 0 run14_14Cuts = true := by decide +kernel

def run14_15Hard : List Nat := [4456911, 4477903, 4483023]

def run14_15Cuts : Marks := [([(17, .cols .cell .cell), (18, .cols (.cols (.rows (.rows .cell (.rows (.rows .cell .cell) (.rows .cell .cell))) (.rows (.rows .cell (.rows .cell
  (.rows .cell (.rows (.rows .cell .cell) .cell)))) (.rows (.rows (.rows .cell .cell) .cell) (.rows (.rows .cell (.rows (.rows .cell .cell) .cell))
  .cell)))) .cell) (.cols (.rows .cell .cell) .cell))], [(4314063, 3159897791, 17), (4317137, 3203464079, 17), (4384230, 3239471148, 7), (4387791,
  3153250973, 17), (4407247, 3149983322, 17)]),
  ([(8, .cols .cell .cell), (18, .cols (.cols (.rows (.rows (.rows (.rows (.rows .cell (.rows .cell (.rows (.rows .cell (.rows .cell .cell)) .cell)))
  (.rows (.rows (.rows .cell (.rows .cell (.rows .cell .cell))) (.rows (.rows .cell .cell) (.rows (.rows .cell .gone) .gone))) (.rows .gone (.rows
  (.rows (.rows .gone .cell) .cell) (.rows .cell (.rows .cell .cell)))))) (.rows (.rows (.rows (.rows (.rows .cell .cell) .cell) (.rows .cell (.rows
  .cell .cell))) (.rows (.rows .cell .cell) .cell)) (.rows (.rows .cell (.rows .cell .cell)) (.rows .cell .cell)))) (.rows (.rows (.rows (.rows .cell
  .cell) .cell) (.rows (.rows .cell .cell) .cell)) (.rows .cell (.rows .cell .cell)))) (.rows (.rows .cell .cell) (.rows (.rows .cell (.rows .cell
  (.rows .cell .cell))) .cell))) .cell) .cell)], [(4468175, 3130334443, 17), (4475343, 3122142727, 17), (4477391, 3118253593, 17), (4479951,
  3110661858, 17), (4480463, 3107927832, 17), (4480975, 3105193915, 17), (4481487, 3101135254, 17), (4481999, 3095667855, 17), (4482511, 3083002245,
  17), (4483535, 946617051, 17), (4484047, 952731407, 17), (4484559, 957249515, 17), (4485071, 959982562, 17), (4485583, 962715501, 17), (4486095,
  965069125, 17), (4488143, 970534242, 17), (4492239, 977270198, 17), (4493775, 979318679, 17), (4494287, 980001452, 17), (4505039, 987900279, 17),
  (4506063, 988582442, 17), (4507599, 989605584, 17), (4517839, 993139584, 17), (4518351, 993309959, 17), (4522959, 994843031, 17), (4527567,
  996375555, 17), (4530127, 997226721, 17), (4602319, 1008167671, 17), (4658639, 1012812547, 17)]),
  ([(18, .cols (.cols (.rows (.rows .cell .cell) .cell) .cell) (.cols .cell .cell))], [(4977615, 1025147200, 17)]),
  ([(18, .cols (.cols (.rows (.rows .cell .cell) .cell) .cell) (.cols .cell .cell))], []),
  ([(18, .cols (.cols (.rows .cell (.rows (.rows .cell .cell) .cell)) .cell) .cell)], [(5442001, 3200617715, 17)]),
  ([(15, .cols (.rows .cell .cell) .cell), (18, .cols (.cols (.rows .cell .cell) .cell) (.cols .cell .cell))], [(5730256, 3188122495, 17)]),
  ([(18, .cols (.cols .cell (.rows .cell (.rows .cell .cell))) (.cols .cell .cell))], [(5812688, 3187731832, 17), (5820370, 3206162903, 17), (5857244,
  3228592674, 12), (5995478, 3218508196, 15)]),
  ([(18, .cols (.cols (.rows .cell .cell) .cell) (.cols .cell .cell))], [(6155735, 3220964037, 14), (6168527, 1039928319, 17)])]

theorem run14_15Sweep : Plane.slim ⟨100, 272, 246, 134, 10, 9, 412, byParts⟩ 7 1 33 10 6 7 261647 0 14 9 16384 463 496 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (9, 1)] [(2, 1), (1, 12), (0, 5)] run14_15Hard run14_15Cuts 16 24 = true := by decide +kernel

theorem run14_15Table : hardAll true 78 0 run14_15Hard = true := by decide +kernel

theorem run14_15Codes : codes true 78 0 run14_15Cuts = true := by decide +kernel

def run14_16Hard : List Nat := []

def run14_16Cuts : Marks := [([], [(4319740, 3270227373, 3)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run14_16Sweep : Plane.slim ⟨100, 272, 246, 134, 10, 9, 412, byParts⟩ 7 0 33 10 6 7 261647 0 14 9 16384 496 512 [(9, 0)] [(0, 16)] run14_16Hard
  run14_16Cuts 16 24 = true := by decide +kernel

theorem run14_16Table : hardAll true 78 0 run14_16Hard = true := by decide +kernel

theorem run14_16Codes : codes true 78 0 run14_16Cuts = true := by decide +kernel

def run14_17Hard : List Nat := []

def run14_17Cuts : Marks := [([], []),
  ([], [(6567429, 1122061541, 33), (6597130, 1115008541, 28)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7977007, 1101509330, 5)]),
  ([], [(8342531, 1127549623, 35)])]

theorem run14_17Sweep : Plane.slim ⟨100, 272, 246, 134, 10, 9, 412, byParts⟩ 7 2 33 10 6 7 261647 0 14 9 16384 1 71 [(9, 0), (9, 1), (9, 2)] [(0, 20),
  (1, 11), (2, 7)] run14_17Hard run14_17Cuts 24 32 = true := by decide +kernel

theorem run14_17Table : hardAll true 78 0 run14_17Hard = true := by decide +kernel

theorem run14_17Codes : codes true 78 0 run14_17Cuts = true := by decide +kernel

end AsIf.Digamma
