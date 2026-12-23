import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run7. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run7_37Hard : List Nat := [5489494, 6145467, 6735247, 6866645, 7847996, 8111877]

def run7_37Cuts : Marks := [([], []),
  ([], []),
  ([(1, .cols .cell .cell)], []),
  ([], [(5032242, 1068538921, 1)]),
  ([(1, .cols (.cols (.cols .cell (.cols .cell (.cols (.rows .cell .cell) .cell))) .cell) .cell)], [(5490753, 1069593324, 1)]),
  ([], [(5623526, 1062007190, 0)]),
  ([], [(6014177, 1072505308, 2)]),
  ([(1, .cols (.cols .cell (.cols .cell (.cols (.cols .cell (.rows (.cols .cell .cell) .cell)) .cell))) .cell)], [(6213079, 1064789291, 0)]),
  ([(3, .cols (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))) .cell)], []),
  ([(3, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([(2, .cols .cell .cell), (3, .cols .cell .cell)], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], [(7784194, 1071863876, 2)]),
  ([(1, .cols .cell .cell), (3, .cols .cell .cell)], []),
  ([(1, .cols .cell .cell)], [(8179659, 1062981876, 0)])]

theorem run7_37Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 11 33 11 7 7 198655 0 7 2 128 49151 53247 [(1, 4), (1, 5), (2, 5), (2,
  6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11)] [(11, 1), (10, 2)] run7_37Hard run7_37Cuts 16 32 = true := by decide +kernel

theorem run7_37Table : hardAll true 71 0 run7_37Hard = true := by decide +kernel

theorem run7_37Codes : codes true 71 0 run7_37Cuts = true := by decide +kernel

def run7_38Hard : List Nat := []

def run7_38Cuts : Marks := [([(1, .cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.rows .cell .cell))))))], [(4248535, 1027434401, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols (.cols .cell (.cols .cell (.rows (.cols .cell (.rows .cell (.cols .cell .cell))) .cell))) (.cols .cell
  .cell))))], [(4641782, 1030917066, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell .cell) (.cols .cell .cell)))], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols (.cols .cell (.rows .cell .cell)) .cell))))], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], [(5297142, 1037927963, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols (.cols (.cols (.rows (.cols .cell .cell) .cell) .cell) .cell) .cell)))], []),
  ([(1, .cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols .cell (.cols (.cols (.cols .cell (.rows .cell .cell)) .cell) .cell)))], [(6017922,
  1046882060, 0)]),
  ([(1, .cols (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)) (.cols .cell .cell))], []),
  ([(1, .cols (.cols .cell .cell) (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols .cell (.rows .cell .cell))) .cell)))], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], []),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], [(7328344, 1056100560, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.rows .cell .cell)))))))], []),
  ([(1, .cols (.cols .cell .cell) (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))))], [(7787140, 1056274104, 0)]),
  ([], [(7983613, 1058024979, 0)]),
  ([(1, .cols .cell .cell)], [(8245637, 1059340127, 0)])]

theorem run7_38Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 10 33 11 7 7 198655 0 7 2 128 53247 54271 [(0, 3), (0, 4), (1, 4), (1,
  5), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10)] [(10, 1)] run7_38Hard run7_38Cuts 16 32 = true := by decide +kernel

theorem run7_38Table : hardAll true 71 0 run7_38Hard = true := by decide +kernel

theorem run7_38Codes : codes true 71 0 run7_38Cuts = true := by decide +kernel

def run7_39Hard : List Nat := []

def run7_39Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) (.rows (.cols (.rows (.cols .cell (.cols (.cols (.cols .cell
  .gone) (.cols .cell .cell)) (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols .cell (.cols .cell (.cols .cell .cell))))) (.rows (.cols (.cols
  .cell .cell) .cell) (.cols (.cols (.cols .cell (.cols .gone .cell)) (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell .cell) .cell)))) (.cols
  (.rows (.cols .cell .cell) .cell) (.rows (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell (.cols .cell .gone)) (.cols (.cols .cell
  .cell) .cell))) (.cols .cell .cell))))) (.cols (.rows (.cols (.rows (.cols .cell .cell) (.cols .cell .cell)) .cell) (.cols (.rows (.cols (.cols
  .cell .cell) .cell) (.cols (.cols .cell (.cols (.cols .gone .cell) .cell)) (.cols .cell .cell))) (.rows .cell (.cols .cell .cell)))) (.rows .cell
  (.cols (.rows .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)) .cell)))) (.cols (.cols (.rows .cell (.cols (.rows .cell (.cols .cell .cell))
  .cell)) (.rows (.cols .cell .cell) .cell)) .cell)) (.cols (.cols (.cols .cell (.rows (.cols .cell .cell) .cell)) .cell) (.cols .cell .cell))) (.cols
  (.cols .cell .cell) (.cols (.cols .cell (.cols (.cols (.rows .cell .cell) .cell) .cell)) .cell)))], [(4248615, 976213322, 0), (4248616, 952912452,
  0), (4248619, 3134504939, 0), (4314158, 988666218, 0), (4314160, 976141811, 0), (4314161, 952226226, 0), (4379706, 945830117, 0), (4379729,
  3159898327, 0), (4445251, 3080796153, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols (.rows .cell .cell) (.rows (.cols .cell (.rows (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols .cell
  .cell))) .cell)) (.cols (.rows (.cols (.rows (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))) (.cols .cell (.cols .cell .cell))) (.rows
  (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols (.cols .cell (.cols (.cols .cell .cell) (.cols .cell .cell))) (.cols (.cols .cell .cell)
  .cell)))) (.cols (.rows .cell .cell) (.rows (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))) (.cols .cell (.cols (.cols .cell .cell)
  .cell))))) (.rows (.cols (.rows .cell (.cols (.cols .cell .cell) .cell)) (.rows .cell (.cols .cell .cell))) (.cols (.rows (.cols (.cols (.cols .cell
  .cell) .cell) (.cols .cell .cell)) (.cols (.cols .cell (.cols .cell (.cols .cell .gone))) (.cols (.cols (.cols .cell .cell) .cell) .cell))) (.rows
  (.cols .cell .cell) (.cols .cell .cell)))))) (.cols (.cols (.rows (.cols (.rows .cell (.cols .cell (.cols .cell (.cols .cell .cell)))) .cell) (.cols
  .cell .cell)) (.rows .cell (.cols (.rows .cell (.cols (.cols .cell .cell) .cell)) .cell))) (.cols .cell (.rows .cell (.cols .cell .cell))))) (.cols
  (.cols (.cols (.rows .cell .cell) .cell) .cell) .cell)) (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) .cell))], [(4510796,
  3104011314, 0), (4510799, 3136504542, 0), (4510809, 3153725901, 0), (4510852, 3171247665, 0), (4576736, 3195116315, 0), (4641819, 1025250824, 0),
  (4641884, 977051188, 0), (4641885, 957620275, 0), (4641886, 3118803137, 0), (4707429, 973556535, 0), (4707430, 3095665615, 0)])]

theorem run7_39Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 8 33 11 7 7 198655 0 7 2 128 54271 55295 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (1, 4), (1, 5), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8)] [(10, 1)] run7_39Hard run7_39Cuts 16 18 = true := by decide +kernel

theorem run7_39Table : hardAll true 71 0 run7_39Hard = true := by decide +kernel

theorem run7_39Codes : codes true 71 0 run7_39Cuts = true := by decide +kernel

def run7_40Hard : List Nat := []

def run7_40Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.cols .cell (.rows (.cols .cell .cell) .cell)) (.cols (.rows (.cols .cell (.rows (.cols .cell (.cols .cell .cell))
  .cell)) .cell) (.rows (.cols (.rows (.cols .cell (.cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell)))) .cell) (.rows (.cols (.cols (.cols
  (.cols .cell .cell) .cell) (.cols .cell .cell)) (.cols .cell .cell)) (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols (.cols .gone .cell)
  .cell) (.cols .cell (.cols .cell .cell)))))) (.cols .cell (.rows (.cols .cell (.cols .cell (.cols .cell .cell))) .cell))))) (.cols (.cols (.rows
  (.cols (.rows (.cols .cell .cell) (.cols (.cols .cell .cell) .cell)) (.rows .cell (.cols .cell .cell))) (.cols (.rows (.cols (.cols (.cols (.cols
  .cell .cell) (.cols .cell .cell)) (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell)) (.cols .cell (.cols (.cols (.cols .cell .gone) (.cols
  .cell .cell)) (.cols .cell .cell)))) (.rows (.cols .cell .cell) (.cols (.cols .cell .cell) (.cols .cell .cell))))) (.rows (.cols .cell .cell) (.cols
  (.rows (.cols (.cols .cell .cell) .cell) .cell) .cell))) (.cols (.rows (.cols .cell .cell) .cell) .cell))) (.cols (.cols .cell .cell) .cell)) (.cols
  .cell .cell))], [(4838519, 927517534, 0), (4969578, 1015969137, 0), (4969606, 982755063, 0), (4969608, 3089067023, 0), (4969617, 3148684484, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell (.cols (.rows .cell .cell) (.rows (.cols (.rows .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)) (.rows
  .cell .cell)) .cell))) (.cols (.cols (.rows (.cols (.rows (.cols .cell .cell) (.cols .cell (.cols .cell (.cols .cell .cell)))) (.rows (.cols (.cols
  (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell (.cols (.cols .cell (.cols .cell .cell))
  (.cols .cell .cell))))) (.cols .cell (.rows (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))) .cell))) (.rows (.cols (.rows (.cols .cell
  .cell) (.cols (.cols .cell .cell) .cell)) .cell) (.cols (.rows (.cols (.cols (.cols .cell (.cols .gone .cell)) (.cols .cell (.cols .cell .cell)))
  (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols .cell (.cols (.cols .cell (.cols .gone .cell)) (.cols .cell .cell)))) (.rows (.cols .cell
  .cell) (.cols (.cols .cell .cell) .cell))))) (.cols (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols .cell .cell)) (.rows .cell (.cols
  .cell .cell))))) (.cols (.cols (.cols (.rows (.cols (.rows (.cols (.cols .cell .cell) .cell) .cell) .cell) .cell) .cell) (.cols .cell .cell))
  .cell)) (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell) (.cols .cell .cell)))], [(5035408, 3189501202, 0), (5100627,
  1025875688, 0), (5101313, 3200388819, 0), (5166241, 3092635384, 0), (5231785, 950492362, 0)])]

theorem run7_40Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 8 33 11 7 7 198655 0 7 2 128 54271 55295 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (1, 4), (1, 5), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8)] [(10, 1)] run7_40Hard run7_40Cuts 18 20 = true := by decide +kernel

theorem run7_40Table : hardAll true 71 0 run7_40Hard = true := by decide +kernel

theorem run7_40Codes : codes true 71 0 run7_40Cuts = true := by decide +kernel

def run7_41Hard : List Nat := [5559512]

def run7_41Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.cols (.rows (.cols .cell .cell) .cell) .cell) (.cols .cell (.rows .cell .cell))) (.cols (.cols (.rows (.cols .cell
  (.rows .cell .cell)) (.cols (.rows (.cols .cell .cell) .cell) .cell)) (.rows (.cols (.rows (.cols .cell (.cols .cell (.cols .cell (.cols .cell
  .cell)))) .cell) (.rows (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell)) (.cols .cell (.cols
  (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell))))) (.cols .cell (.rows .cell .cell)))) (.cols (.rows (.cols (.rows (.cols .cell
  .cell) (.cols (.cols .cell .cell) .cell)) (.rows .cell .cell)) (.cols (.rows (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell))
  (.cols .cell .cell)) (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)))) (.rows (.cols .cell .cell) (.cols (.cols .cell
  (.cols .cell .cell)) (.cols .cell .cell))))) (.rows (.cols .cell .cell) (.cols (.rows .cell (.cols .cell .cell)) .cell))))) (.cols (.cols (.cols
  (.rows (.cols .cell (.rows .cell .cell)) (.cols .cell .cell)) .cell) (.cols (.rows (.cols .cell .cell) .cell) .cell)) (.cols .cell .cell))) (.cols
  (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)))], [(5297330, 3117695429, 0), (5297393, 3172581043, 0), (5362873, 965033654, 0), (5428373,
  1020628059, 0), (5493964, 3133039714, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) (.cols (.cols .cell (.rows (.cols .cell .cell) .cell)) (.cols (.rows (.cols (.rows .cell (.cols .cell
  .cell)) (.cols (.rows (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell .cell)) .cell) (.rows (.cols .cell .cell) (.cols (.cols
  (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell .cell))))) (.cols (.cols (.rows .cell .cell) .cell) (.cols (.rows .cell .cell) (.rows .cell
  .cell)))) (.cols (.rows (.cols (.rows .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)) .cell) (.cols (.rows (.cols (.cols .cell (.cols .cell
  .cell)) (.cols (.cols .cell .cell) .cell)) .cell) (.rows (.cols .cell .cell) (.cols (.cols .cell (.cols .gone .cell)) (.cols .cell .cell))))) (.rows
  (.cols (.rows .cell (.cols .cell (.cols (.cols .cell .cell) .cell))) .cell) (.cols (.rows .cell (.cols .cell .cell)) .cell)))))) (.cols (.cols
  (.cols (.cols (.rows .cell .cell) .cell) (.cols (.rows .cell .cell) .cell)) (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell))) (.cols (.cols
  (.cols .cell .cell) .cell) (.cols .cell (.cols .cell (.cols .cell (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) .cell))))))], [(5559525,
  3158081611, 0), (5625047, 985443621, 0), (5625049, 965217297, 0), (5625051, 3127994411, 0), (5625266, 3188014174, 0), (5690518, 1026895822, 0),
  (5755925, 1039970250, 0), (5756137, 952391597, 0)])]

theorem run7_41Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 7 33 11 7 7 198655 0 7 2 128 54271 55295 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (2, 6), (2, 7)] [(10, 1)] run7_41Hard run7_41Cuts 20 22 = true := by decide +kernel

theorem run7_41Table : hardAll true 71 0 run7_41Hard = true := by decide +kernel

theorem run7_41Codes : codes true 71 0 run7_41Cuts = true := by decide +kernel

def run7_42Hard : List Nat := []

def run7_42Cuts : Marks := [([(1, .cols (.cols (.cols .cell (.cols .cell (.cols (.cols (.rows .cell .cell) (.rows (.cols (.rows .cell .cell) .cell) .cell)) (.cols (.rows (.cols
  (.rows .cell .cell) (.rows .cell (.cols .cell (.cols .cell .cell)))) .cell) (.rows (.cols (.rows (.cols (.cols .cell (.cols .gone .cell)) (.cols
  (.cols .cell .cell) (.cols .cell .cell))) .cell) (.rows (.cols .cell .cell) (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell .cell)
  .cell)))) (.cols (.rows .cell .cell) (.rows (.cols .cell .cell) .cell))))))) (.cols (.cols (.cols (.cols (.rows (.cols (.rows (.cols .cell .cell)
  (.cols .cell .cell)) .cell) (.cols (.rows (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell)) .cell) (.rows
  (.cols .cell .cell) (.cols (.cols (.cols .cell .gone) (.cols .cell .cell)) (.cols .cell .cell))))) (.rows (.cols .cell (.rows .cell .cell)) (.cols
  (.rows .cell (.cols .cell .cell)) .cell))) (.cols .cell .cell)) (.cols (.cols (.rows .cell (.cols .cell .cell)) .cell) .cell)) (.cols .cell .cell)))
  (.cols (.cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell)))], [(5821665, 1008375708, 0), (5821681,
  3087080635, 0), (5887049, 1037199004, 0), (5887223, 981699545, 0), (5952768, 963876755, 0), (5952771, 3133874798, 0), (6018312, 937594769, 0),
  (6018317, 3141610481, 0)]),
  ([(1, .cols (.cols (.cols .cell (.cols (.cols .cell (.cols (.rows (.cols (.rows .cell .cell) .cell) .cell) .cell)) (.cols (.cols .cell (.rows .cell
  .cell)) (.cols .cell (.rows (.cols .cell (.rows .cell (.cols .cell .cell))) (.cols .cell .cell)))))) (.cols (.cols (.cols (.cols (.rows (.cols .cell
  (.rows .cell .cell)) (.cols (.rows (.cols .cell .cell) .cell) (.rows (.cols (.cols .cell .cell) .cell) .cell))) (.rows (.cols (.rows (.cols (.cols
  (.cols .cell .cell) (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell)) (.rows (.cols .cell .cell) (.cols (.cols (.cols
  .cell .cell) (.cols .cell .cell)) (.cols .cell .cell)))) (.cols (.rows .cell .cell) (.rows (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols
  (.cols .cell .cell) .cell))))) (.cols (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols (.rows (.cols (.cols (.cols .cell .cell) .cell)
  .cell) (.cols .cell (.cols .cell (.cols .cell .cell)))) (.rows (.cols .cell .cell) (.cols (.cols (.cols .cell .cell) .cell) .cell)))) (.rows .cell
  (.cols (.rows .cell .cell) (.rows .cell (.cols .cell .cell)))))) (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell .cell) .cell))) (.cols
  (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) (.cols (.cols .cell .cell) .cell)))], [(6083852, 990812428, 0), (6083854, 981544340,
  0), (6083857, 3125928899, 0), (6149399, 956994656, 0), (6149422, 3160336445, 0), (6149649, 3189486215, 0), (6214941, 982022468, 0), (6214943,
  3105872726, 0), (6215035, 3177400860, 0)])]

theorem run7_42Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 7 33 11 7 7 198655 0 7 2 128 54271 55295 [(0, 0), (0, 1), (0, 2), (0,
  3), (1, 3), (1, 4), (2, 4), (2, 5), (2, 6), (2, 7)] [(10, 1)] run7_42Hard run7_42Cuts 22 24 = true := by decide +kernel

theorem run7_42Table : hardAll true 71 0 run7_42Hard = true := by decide +kernel

theorem run7_42Codes : codes true 71 0 run7_42Cuts = true := by decide +kernel

def run7_43Hard : List Nat := [6608203]

def run7_43Cuts : Marks := [([(1, .cols (.cols (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols (.rows .cell .cell) .cell)))) (.cols (.cols (.cols
  (.cols .cell (.rows .cell .cell)) (.cols (.rows (.cols (.rows .cell .cell) (.rows (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell
  .cell))) .cell)) (.cols (.rows (.cols .cell (.cols .cell .cell)) .cell) .cell)) (.rows (.cols (.rows (.cols (.cols (.cols .cell .cell) .cell) .cell)
  (.cols .cell (.cols .cell (.cols .gone .cell)))) (.rows .cell (.cols (.cols .cell .cell) .cell))) (.cols (.rows .cell .cell) (.rows (.cols .cell
  (.cols .cell (.cols .cell .cell))) .cell))))) (.cols (.cols (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols (.rows (.cols (.cols .cell
  .cell) .cell) (.cols .cell (.cols (.cols .cell .cell) (.cols .cell .cell)))) (.rows .cell (.cols (.cols .cell .cell) .cell)))) (.rows (.cols .cell
  .cell) (.cols (.rows .cell .cell) .cell))) (.cols (.rows .cell (.cols .cell .cell)) .cell))) (.cols (.cols .cell (.cols (.rows (.cols (.rows .cell
  .cell) .cell) .cell) (.rows .cell .cell))) .cell))) (.cols (.cols (.cols .cell .cell) .cell) .cell))], [(6345978, 1023158995, 0), (6345998,
  1016777959, 0), (6346030, 3109286645, 0), (6411489, 1028446664, 0), (6411547, 1014971024, 0), (6411567, 997046975, 0), (6411573, 940650343, 0),
  (6476977, 1034506189, 0), (6477068, 1022161129, 0), (6477118, 3128542940, 0), (6477120, 3138197935, 0), (6542620, 1019399252, 0), (6542648,
  1004962359, 0), (6542649, 1003675044, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell (.cols .cell (.cols .cell (.rows (.cols .cell (.rows .cell .cell)) .cell)))) .cell) (.cols (.cols (.cols (.cols
  .cell (.rows .cell .cell)) (.cols (.rows .cell .cell) (.rows (.cols .cell (.rows .cell .cell)) .cell))) (.cols (.cols (.rows (.cols (.rows .cell
  .cell) (.rows (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .gone .cell) (.cols .cell .cell))) (.cols .cell .cell))) (.cols .cell (.rows
  (.cols .cell .cell) .cell))) (.rows (.cols (.rows (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols (.cols (.cols .cell .cell) (.cols .cell
  .cell)) (.cols (.cols .cell .cell) .cell))) (.rows .cell (.cols .cell .cell))) (.cols (.rows .cell .cell) (.rows (.cols (.cols .cell (.cols .cell
  .cell)) (.cols .cell (.cols .cell .cell))) .cell)))) (.cols (.rows (.cols (.rows .cell .cell) .cell) (.cols (.rows (.cols .cell .cell) (.cols (.cols
  (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell .cell))) (.rows .cell (.cols .cell .cell)))) (.rows .cell (.cols (.rows .cell .cell)
  .cell))))) (.cols (.cols (.cols (.rows .cell (.cols (.rows .cell (.cols .cell .cell)) .cell)) .cell) (.cols .cell .cell)) (.cols .cell (.cols .cell
  .cell))))) (.cols (.cols (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell)) .cell) .cell))], [(6673659, 1029016621, 0), (6673742,
  992396116, 0), (6673746, 957356652, 0), (6739288, 979392399, 0), (6804827, 995902551, 0), (6804833, 3112655412, 0)])]

theorem run7_43Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 8 33 11 7 7 198655 0 7 2 128 54271 55295 [(0, 0), (0, 1), (0, 2), (0,
  3), (1, 3), (1, 4), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8)] [(10, 1)] run7_43Hard run7_43Cuts 24 26 = true := by decide +kernel

theorem run7_43Table : hardAll true 71 0 run7_43Hard = true := by decide +kernel

theorem run7_43Codes : codes true 71 0 run7_43Cuts = true := by decide +kernel

def run7_44Hard : List Nat := []

def run7_44Cuts : Marks := [([(1, .cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols (.cols .cell (.cols .cell (.rows (.cols .cell (.rows (.cols .cell
  .cell) .cell)) .cell))) (.cols (.cols (.rows .cell .cell) (.rows (.cols (.rows .cell (.cols .cell (.cols .cell (.cols .cell .cell)))) (.rows .cell
  .cell)) .cell)) (.cols (.rows (.cols (.rows .cell .cell) (.rows (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell .cell)) (.cols
  (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols .cell .cell))))) (.cols .cell (.rows .cell .cell))) (.rows (.cols (.rows (.cols .cell .cell)
  (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.rows .cell (.cols (.cols .cell .cell) .cell))) (.cols (.rows (.cols .cell (.cols .cell (.cols
  .cell .cell))) (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.rows (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell (.cols
  .cell .cell))) (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols .cell .cell))))))))) (.cols (.cols (.cols (.rows (.cols (.rows .cell
  (.cols .cell .cell)) (.rows .cell (.cols .cell (.cols .cell .cell)))) (.cols (.rows .cell (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols
  .cell .cell) .cell))) (.rows .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)))) (.rows .cell (.cols .cell .cell))) (.cols .cell .cell)) (.cols
  (.cols (.rows .cell (.cols .cell .cell)) .cell) .cell)))) (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)) (.cols .cell
  .cell)))], [(6870367, 1001116165, 0), (6935922, 3137371798, 0), (7001462, 3103915775, 0), (7001492, 3163961662, 0)])]

theorem run7_44Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 7 33 11 7 7 198655 0 7 2 128 54271 55295 [(0, 0), (0, 1), (0, 2), (0,
  3), (1, 3), (1, 4), (2, 4), (2, 5), (2, 6), (2, 7)] [(10, 1)] run7_44Hard run7_44Cuts 26 27 = true := by decide +kernel

theorem run7_44Table : hardAll true 71 0 run7_44Hard = true := by decide +kernel

theorem run7_44Codes : codes true 71 0 run7_44Cuts = true := by decide +kernel

def run7_45Hard : List Nat := [7525805]

def run7_45Cuts : Marks := [([(1, .cols (.cols .cell (.cols (.cols (.cols (.cols .cell (.rows .cell .cell)) (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) .cell)) (.cols
  (.cols .cell (.rows (.cols .cell (.rows .cell (.cols (.cols .cell .cell) .cell))) .cell)) (.cols (.rows .cell .cell) (.rows (.cols .cell (.rows
  .cell .cell)) (.cols (.rows .cell .cell) .cell))))) (.cols (.cols (.cols (.rows (.cols (.rows (.cols .cell (.cols (.cols .cell .cell) (.cols .cell
  .cell))) .cell) (.rows (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell)))) (.cols (.rows
  .cell .cell) (.rows .cell .cell))) (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols (.rows (.cols (.cols .cell (.cols .cell .cell))
  (.cols .cell .cell)) (.cols .cell .cell)) (.rows (.cols .cell .cell) (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell .cell))))))
  (.cols (.rows (.cols .cell .cell) (.cols (.rows (.cols .cell .cell) (.cols .cell .cell)) .cell)) (.rows .cell (.cols (.rows (.cols .cell .cell)
  .cell) .cell)))) (.cols (.cols (.rows .cell (.cols .cell (.rows (.cols (.cols .cell .cell) .cell) .cell))) (.rows .cell (.cols .cell .cell)))
  .cell)))) (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell .cell)))], [(7132547, 972010077, 0), (7132554, 3145244938, 0),
  (7198285, 3187005794, 0), (7263627, 998424530, 0), (7263632, 981014126, 0), (7328817, 1046062664, 0), (7329179, 3134109552, 0)]),
  ([(1, .cols (.cols .cell (.cols (.cols .cell (.cols (.cols .cell (.rows .cell .cell)) (.cols .cell (.rows (.cols (.rows (.cols .cell .cell) .cell)
  .cell) .cell)))) (.cols (.cols (.cols (.rows .cell .cell) (.rows (.cols (.rows .cell .cell) (.rows .cell .cell)) (.cols .cell (.rows .cell .cell))))
  (.cols (.rows (.cols (.rows (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) .cell)) (.cols .cell (.cols (.cols .cell .cell)
  (.cols .cell .gone)))) (.rows (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols (.cols .cell .cell) .cell) .cell))) (.cols (.rows .cell
  .cell) (.rows (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols .cell .cell))) .cell))) (.rows (.cols .cell .cell) (.cols (.rows (.cols
  (.cols .cell .cell) .cell) (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell))) (.rows .cell (.cols (.cols (.cols .cell
  .cell) .cell) .cell)))))) (.cols (.cols (.rows (.cols .cell (.rows .cell .cell)) (.cols (.rows (.cols .cell .cell) (.cols .cell .cell)) (.rows .cell
  .cell))) (.rows .cell (.cols .cell .cell))) (.cols .cell .cell))))) (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols (.cols
  .cell .cell) .cell)) (.cols .cell .cell)))], [(7394705, 1007546904, 0), (7394719, 957315408, 0), (7394747, 3163231057, 0), (7395016, 3191737631, 0),
  (7460262, 897647305, 0), (7526183, 3195306862, 0), (7591343, 993156191, 0)])]

theorem run7_45Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 8 33 11 7 7 198655 0 7 2 128 54271 55295 [(0, 0), (0, 1), (0, 2), (0,
  3), (1, 3), (1, 4), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8)] [(10, 1)] run7_45Hard run7_45Cuts 27 29 = true := by decide +kernel

theorem run7_45Table : hardAll true 71 0 run7_45Hard = true := by decide +kernel

theorem run7_45Codes : codes true 71 0 run7_45Cuts = true := by decide +kernel

def run7_46Hard : List Nat := []

def run7_46Cuts : Marks := [([(1, .cols (.cols .cell (.cols (.cols .cell (.cols (.cols .cell (.rows (.cols (.rows .cell .cell) .cell) .cell)) .cell)) (.cols (.cols (.cols .cell
  (.rows (.cols .cell .cell) .cell)) (.cols (.rows (.cols (.rows .cell .cell) (.rows .cell .cell)) .cell) (.rows (.cols (.rows .cell .cell) (.rows
  (.cols (.cols .cell (.cols .cell .gone)) (.cols (.cols .cell .cell) .cell)) .cell)) (.cols .cell (.rows (.cols .cell (.cols .cell .cell)) .cell)))))
  (.cols (.cols (.rows (.cols (.rows (.cols .cell .cell) (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell .cell))) (.rows .cell
  (.cols .cell .cell))) (.cols (.rows (.cols .cell .cell) .cell) (.rows (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell .cell))
  (.cols .cell (.cols (.cols .cell .cell) (.cols .cell .gone)))))) (.rows (.cols .cell .cell) (.cols (.rows (.cols (.cols .cell .cell) .cell) (.cols
  (.cols (.cols .cell .cell) .cell) .cell)) (.rows (.cols .cell .cell) .cell)))) (.cols (.rows .cell (.cols .cell .cell)) (.rows .cell .cell))))))
  (.cols (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell .cell)) (.cols (.cols .cell (.cols .cell .cell)) .cell)) (.cols
  (.cols .cell .cell) .cell)))], [(7656890, 949723067, 0), (7656892, 3130449910, 0), (7722234, 1039501188, 0), (7722430, 987603968, 0), (7787975,
  963134520, 0), (7787981, 3143827047, 0), (7787992, 3156711782, 0), (7788056, 3175885187, 0), (7853517, 974504608, 0), (7853518, 3090511675, 0),
  (7853549, 3164395494, 0)]),
  ([(1, .cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols .cell (.cols (.cols .cell (.cols .cell (.rows .cell .cell))) (.cols (.cols
  (.rows (.cols (.rows .cell (.cols (.cols .cell .cell) .cell)) (.rows .cell .cell)) (.cols .cell (.rows .cell .cell))) (.rows (.cols (.rows (.cols
  (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) (.cols .cell .cell))) .cell) (.rows (.cols (.cols .cell .cell) .cell) (.cols .cell
  (.cols (.cols .gone .cell) (.cols .cell .cell))))) (.cols .cell (.rows .cell .cell)))) (.cols (.rows (.cols (.rows .cell (.cols .cell .cell)) (.rows
  .cell (.cols .cell .cell))) (.cols (.rows (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell)) (.cols .cell
  (.cols .cell .cell))) (.rows (.cols .cell .cell) (.cols (.cols (.cols .cell .gone) (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell))))) (.rows
  .cell (.cols (.rows (.cols .cell .cell) (.cols .cell .cell)) .cell))))))) (.cols (.cols (.cols (.cols (.cols (.rows .cell .cell) (.rows (.cols
  (.rows .cell (.cols .cell .cell)) .cell) .cell)) (.cols .cell .cell)) (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell
  .cell) (.cols (.cols (.cols .cell .cell) .cell) .cell))))], [(7919060, 966126682, 0), (7919061, 3115100443, 0), (7984603, 3081525057, 0), (8050058,
  1029388343, 0), (8115675, 1006766621, 0), (8115687, 973933392, 0), (8115688, 3097894835, 0)])]

theorem run7_46Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 8 33 11 7 7 198655 0 7 2 128 54271 55295 [(0, 0), (0, 1), (0, 2), (0,
  3), (1, 3), (1, 4), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8)] [(10, 1)] run7_46Hard run7_46Cuts 29 31 = true := by decide +kernel

theorem run7_46Table : hardAll true 71 0 run7_46Hard = true := by decide +kernel

theorem run7_46Codes : codes true 71 0 run7_46Cuts = true := by decide +kernel

def run7_47Hard : List Nat := []

def run7_47Cuts : Marks := [([(1, .cols (.cols (.cols (.cols .cell (.cols (.cols .cell (.rows .cell (.cols .cell (.rows .cell .cell)))) .cell)) .cell) (.cols (.cols .cell (.cols
  .cell .cell)) (.cols .cell (.cols (.cols (.rows .cell (.cols .cell (.rows .cell .cell))) (.rows .cell .cell)) (.cols (.rows (.cols (.rows .cell
  .cell) (.rows (.cols .cell (.cols .cell (.cols .cell .cell))) .cell)) .cell) (.rows (.cols (.rows (.cols (.cols (.cols .cell .cell) .cell) .cell)
  (.cols .cell (.cols .cell (.cols .cell .cell)))) (.rows .cell (.cols (.cols .cell .cell) .cell))) (.cols (.rows .cell .cell) (.rows (.cols (.cols
  .cell (.cols .cell .cell)) (.cols (.cols .gone .cell) .cell)) .cell)))))))) (.cols (.cols (.cols (.cols (.cols (.rows (.cols .cell (.rows .cell
  .cell)) (.cols (.rows (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols (.cols .cell
  .cell) .cell))) (.rows .cell (.cols (.cols .cell .cell) .cell)))) (.rows (.cols .cell (.rows .cell .cell)) (.cols .cell .cell))) (.cols .cell
  .cell)) (.cols (.cols .cell (.rows .cell (.cols .cell .cell))) (.cols (.rows .cell (.cols .cell (.rows .cell (.cols .cell .cell)))) .cell))) (.cols
  (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell .cell)))) (.cols .cell .cell)))], [(8246773, 3110399796, 0), (8312272, 1020873474, 0),
  (8312315, 3070753827, 0), (8312316, 3122953087, 0), (8377815, 1020660079, 0), (8377857, 960488755, 0), (8377862, 3141483144, 0)])]

theorem run7_47Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 7 33 11 7 7 198655 0 7 2 128 54271 55295 [(0, 0), (0, 1), (0, 2), (0,
  3), (1, 3), (1, 4), (2, 4), (2, 5), (2, 6), (2, 7)] [(10, 1)] run7_47Hard run7_47Cuts 31 32 = true := by decide +kernel

theorem run7_47Table : hardAll true 71 0 run7_47Hard = true := by decide +kernel

theorem run7_47Codes : codes true 71 0 run7_47Cuts = true := by decide +kernel

def run7_48Hard : List Nat := []

def run7_48Cuts : Marks := [([(1, .cols (.cols .cell .cell) .cell)], [(4249994, 3210988668, 0)]),
  ([(1, .cols .cell .cell)], []),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell)], [(4905469, 3211563494, 0)]),
  ([(1, .cols .cell .cell)], []),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols .cell .cell))], [(5298307, 3206517819, 0)]),
  ([(1, .cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell .cell))], []),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) .cell)], [(5953540, 3204098519, 0), (6019212, 3205763505, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols .cell (.cols (.rows .cell (.cols .cell .cell)) (.rows .cell (.cols (.rows (.cols (.cols .cell .cell) .cell)
  .cell) .cell)))) .cell) .cell) .cell) (.cols .cell .cell))], [(6150941, 3213300332, 0), (6281345, 3205333539, 0)]),
  ([(1, .cols (.cols .cell .cell) (.cols (.cols .cell .cell) (.cols .cell .cell)))], []),
  ([(1, .cols (.cols .cell .cell) .cell)], [(6609648, 3212652076, 0), (6806057, 3209878733, 0)]),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell)], []),
  ([(1, .cols (.cols (.cols .cell .cell) .cell) .cell)], []),
  ([(1, .cols (.cols (.cols .cell .cell) (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols .cell (.cols .cell (.cols (.cols (.cols .cell .cell)
  .cell) .cell))))], [(7854569, 3207960246, 0)]),
  ([(1, .cols (.cols .cell .cell) (.cols .cell .cell))], [(7920075, 3207520595, 0), (8051330, 3209690706, 0), (8116354, 3202295707, 0)]),
  ([(1, .cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell))], [])]

theorem run7_48Sweep : Plane.slim ⟨100, 510, 250, 136, 11, 16, 650, byParts⟩ 7 9 33 11 7 7 198655 0 7 2 128 55295 56319 [(0, 1), (0, 2), (0, 3), (1,
  3), (1, 4), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9)] [(10, 1)] run7_48Hard run7_48Cuts 16 32 = true := by decide +kernel

theorem run7_48Table : hardAll true 71 0 run7_48Hard = true := by decide +kernel

theorem run7_48Codes : codes true 71 0 run7_48Cuts = true := by decide +kernel

end AsIf.Digamma
