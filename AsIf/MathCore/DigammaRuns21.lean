import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run6. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run6_32Hard : List Nat := []

def run6_32Cuts : Marks := [([], []),
  ([], []),
  ([], [(4916483, 1083238637, 7)]),
  ([], []),
  ([], [(5441944, 1083133858, 6)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(8, .cols .cell .cell)], []),
  ([(4, .cols .cell (.cols .cell .cell))], []),
  ([(2, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(8327376, 1083235730, 5)])]

theorem run6_32Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 11 33 11 8 7 133119 0 6 1 64 65535 81919 [(1, 9), (1, 10), (1, 11)]
  [(11, 8)] run6_32Hard run6_32Cuts 16 32 = true := by decide +kernel

theorem run6_32Table : hardAll true 70 0 run6_32Hard = true := by decide +kernel

theorem run6_32Codes : codes true 70 0 run6_32Cuts = true := by decide +kernel

def run6_33Hard : List Nat := []

def run6_33Cuts : Marks := [([], [(4287792, 1074111531, 2), (4288359, 1073817069, 2)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(2, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([(2, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell)], [(6648304, 1074184358, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run6_33Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 11 33 11 8 7 133119 0 6 1 64 81919 98303 [(1, 9), (1, 10), (1, 11)]
  [(11, 8)] run6_33Hard run6_33Cuts 16 32 = true := by decide +kernel

theorem run6_33Table : hardAll true 70 0 run6_33Hard = true := by decide +kernel

theorem run6_33Codes : codes true 70 0 run6_33Cuts = true := by decide +kernel

def run6_34Hard : List Nat := []

def run6_34Cuts : Marks := [([], [(4295522, 1064737552, 1)]),
  ([], [(4691808, 1053809013, 0)]),
  ([(1, .cols .cell .cell)], []),
  ([(1, .cols (.cols .cell .cell) (.cols .cell (.cols (.cols (.cols .cell (.rows .cell (.cols (.cols .cell (.cols .cell (.cols (.cols .cell .cell)
  .cell))) .cell))) .cell) .cell))), (3, .cols .cell .cell)], []),
  ([(1, .cols (.cols .cell .cell) .cell)], [(5345422, 1062030132, 0)]),
  ([], []),
  ([(2, .cols .cell (.cols .cell (.cols .cell .cell)))], [(5867088, 1067860218, 2), (5869568, 1063103166, 0)]),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols .cell .cell)], [(6524005, 1066013809, 1)]),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([], []),
  ([(2, .cols .cell .cell)], [(7443403, 1061714634, 0)]),
  ([], []),
  ([(3, .cols .cell .cell)], [(7967375, 1063299875, 0), (8093899, 1070939736, 2)]),
  ([(1, .cols .cell (.cols .cell .cell))], [(8360164, 1065072272, 0)])]

theorem run6_34Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 11 33 11 8 7 133119 0 6 1 64 98303 104447 [(0, 1), (0, 2), (0, 3), (0,
  4), (0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11)] [(11, 3)] run6_34Hard run6_34Cuts 16 32 = true := by decide +kernel

theorem run6_34Table : hardAll true 70 0 run6_34Hard = true := by decide +kernel

theorem run6_34Codes : codes true 70 0 run6_34Cuts = true := by decide +kernel

def run6_35Hard : List Nat := []

def run6_35Cuts : Marks := [([(1, .cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell (.cols .cell (.cols (.rows (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell)
  (.rows (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols .cell (.cols (.cols .cell (.cols .cell .cell))
  (.cols (.cols .gone .cell) (.cols .cell .cell)))))) .cell)))) (.cols (.cols (.cols (.rows (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell)
  (.cols .cell (.cols .cell .cell))) (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell (.cols (.cols (.cols .cell (.cols .cell (.cols .cell
  .gone))) (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) .cell)) (.cols (.cols .cell .cell) .cell)))) (.rows (.cols .cell .cell) (.cols
  (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell)) .cell))) (.cols (.rows .cell (.cols .cell .cell)) .cell)) (.cols (.cols
  .cell (.rows (.cols .cell .cell) .cell)) (.cols .cell .cell)))))], [(4300173, 1020464888, 0), (4300238, 1009587507, 0), (4300283, 894278555, 0),
  (4300295, 3141070082, 0), (4300391, 3167800054, 0), (4300403, 3169326892, 0), (4431398, 953242950, 0), (4431399, 3104742894, 0)]),
  ([(1, .cols .cell (.cols (.cols .cell (.cols (.cols .cell (.rows .cell (.cols .cell (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)))))
  (.cols .cell (.rows .cell .cell)))) (.cols (.cols (.cols (.rows .cell .cell) (.rows (.cols (.cols .cell (.cols (.cols (.cols .cell (.cols .gone
  .cell)) (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell .cell) (.cols .cell .cell)))) (.cols (.cols (.cols .cell .cell) (.cols .cell .cell))
  (.cols .cell .cell))) (.cols .cell (.cols (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))) (.cols .cell (.cols (.cols .cell .cell)
  (.cols (.cols .cell .gone) (.cols .cell .cell)))))))) (.cols (.rows (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols (.cols (.cols (.cols
  (.cols .cell .cell) .cell) .cell) .cell) (.cols .cell .cell))) (.rows (.cols .cell .cell) (.cols .cell .cell)))) (.cols (.cols (.rows (.cols .cell
  .cell) .cell) .cell) (.cols .cell .cell)))))], [(4561816, 1042603730, 0), (4561895, 1041405361, 0), (4562496, 998624880, 0), (4562513, 948429243,
  0), (4562572, 3160674036, 0), (4562689, 3173732227, 0), (4693605, 1001344616, 0), (4693616, 993249924, 0), (4693628, 3101080333, 0), (4693682,
  3159620303, 0)])]

theorem run6_35Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 10 33 11 8 7 133119 0 6 1 64 104447 106495 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10)] [(11, 1)] run6_35Hard run6_35Cuts 16 18 = true := by decide +kernel

theorem run6_35Table : hardAll true 70 0 run6_35Hard = true := by decide +kernel

theorem run6_35Codes : codes true 70 0 run6_35Cuts = true := by decide +kernel

def run6_36Hard : List Nat := [4955860]

def run6_36Cuts : Marks := [([(1, .cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell (.cols .cell (.cols (.rows .cell .cell) .cell))) (.cols (.cols (.cols (.rows .cell
  .cell) (.rows (.cols .cell .cell) .cell)) (.cols (.rows (.cols .cell (.cols (.cols (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) (.cols
  .gone .cell))) (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols .cell .cell))) (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols
  .cell .cell)))) (.rows (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols (.cols (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) (.cols
  .cell (.cols .cell .cell)))) (.cols (.cols (.cols (.cols .gone .cell) .cell) (.cols .cell .cell)) (.cols .cell .cell))) (.cols (.cols .cell .cell)
  .cell))))) (.cols (.cols (.rows .cell (.cols .cell .cell)) (.rows .cell (.cols .cell (.cols (.cols .cell .cell) .cell)))) (.cols .cell .cell)))))],
  [(4824737, 981905786, 0), (4824738, 978257742, 0), (4824741, 949972197, 0), (4824742, 3106523685, 0), (4824764, 3148937818, 0), (4955855,
  3102110972, 0), (4955867, 3141727517, 0), (4956002, 3172000739, 0), (4956056, 3175502965, 0)]),
  ([(1, .cols .cell (.cols (.cols (.cols .cell (.cols .cell (.rows (.cols .cell .cell) .cell))) (.cols .cell .cell)) (.cols (.cols .cell (.cols (.rows
  .cell .cell) (.rows (.cols .cell (.cols .cell (.cols (.cols .cell .cell) (.cols (.cols (.cols .gone .cell) .cell) (.cols .cell .cell))))) .cell)))
  (.cols (.cols (.rows (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) .cell) (.cols (.cols .cell .cell) (.cols .cell (.cols .cell
  (.cols .cell .cell))))) (.cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))) (.cols (.cols (.cols (.cols (.cols .gone
  .cell) .cell) (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell .cell)))) (.rows (.cols .cell .cell) (.cols (.cols .cell .cell) (.cols (.cols
  (.cols (.cols .cell .cell) .cell) .cell) .cell)))) (.cols (.rows .cell (.cols .cell .cell)) .cell)))))], [(5086965, 973900732, 0), (5086967,
  946950653, 0), (5086968, 3107889034, 0), (5217910, 1025872407, 0), (5218079, 953831814, 0), (5218087, 3136165246, 0)])]

theorem run6_36Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 10 33 11 8 7 133119 0 6 1 64 104447 106495 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10)] [(11, 1)] run6_36Hard run6_36Cuts 18 20 = true := by decide +kernel

theorem run6_36Table : hardAll true 70 0 run6_36Hard = true := by decide +kernel

theorem run6_36Codes : codes true 70 0 run6_36Cuts = true := by decide +kernel

def run6_37Hard : List Nat := []

def run6_37Cuts : Marks := [([(1, .cols (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)) (.cols (.cols .cell (.cols (.cols .cell (.rows .cell (.cols .cell .cell)))
  .cell)) (.cols (.cols .cell (.cols (.rows (.cols .cell .cell) .cell) .cell)) (.cols (.cols (.rows (.cols .cell .cell) .cell) (.rows (.cols (.cols
  (.cols (.cols .cell .cell) (.cols (.cols (.cols .gone .cell) (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell))) (.cols (.cols .cell .cell)
  (.cols (.cols (.cols .cell .cell) .cell) .cell))) (.cols (.cols .cell .cell) .cell)) (.cols .cell (.cols (.cols (.cols (.cols .cell .cell) .cell)
  (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell .gone)))) (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell))
  (.cols .cell .cell)))))) (.cols (.rows (.cols .cell .cell) (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell))) .cell)))))], [(5349191,
  939785158, 0), (5349193, 3119244506, 0), (5349198, 3134767606, 0), (5349199, 3136836156, 0), (5349215, 3149687091, 0), (5349222, 3153312209, 0),
  (5349253, 3161752325, 0), (5349285, 3166286702, 0), (5478675, 1052650655, 0), (5480197, 1020232011, 0), (5480302, 950875947, 0), (5480303,
  3106306602, 0)]),
  ([(1, .cols .cell (.cols (.cols .cell (.cols (.cols .cell (.rows .cell .cell)) (.cols .cell (.rows .cell (.cols (.cols .cell .cell) .cell))))) (.cols
  (.cols (.cols .cell (.rows .cell .cell)) .cell) (.cols (.cols (.rows .cell .cell) (.rows (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols
  .cell (.cols .cell (.cols .cell .cell))))) (.cols (.rows (.cols (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols (.cols .cell .cell) (.cols
  .gone .cell))) (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell .cell))))) (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols
  (.cols .cell .cell) .cell)) .cell)) (.cols (.cols .cell .cell) (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols .cell (.cols .cell
  (.cols (.cols .gone .cell) (.cols .cell .cell))))))) (.rows (.cols .cell .cell) (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols
  .cell .cell)) (.cols .cell .cell))))))))], [(5611285, 1023199427, 0), (5611405, 989862463, 0), (5611413, 933216622, 0), (5611418, 3130795324, 0),
  (5611420, 3134955058, 0), (5742516, 988397650, 0), (5742523, 951209521, 0), (5742524, 3106231303, 0), (5742548, 3150197423, 0)]),
  ([(1, .cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols .cell (.cols (.rows (.cols .cell (.cols
  (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell)) .cell) (.rows (.cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))) (.cols
  (.cols (.cols (.cols .cell (.cols .gone .cell)) (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell)) (.cols .cell .cell))) (.cols .cell (.cols
  .cell (.cols .cell .cell)))))))))], [(5873633, 942309373, 0), (5873634, 3109326014, 0), (5873636, 3124018449, 0), (5873660, 3151375397, 0),
  (6004283, 1038216132, 0)])]

theorem run6_37Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 10 33 11 8 7 133119 0 6 1 64 104447 106495 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10)] [(11, 1)] run6_37Hard run6_37Cuts 20 23 = true := by decide +kernel

theorem run6_37Table : hardAll true 70 0 run6_37Hard = true := by decide +kernel

theorem run6_37Codes : codes true 70 0 run6_37Cuts = true := by decide +kernel

def run6_38Hard : List Nat := []

def run6_38Cuts : Marks := [([(1, .cols (.cols .cell .cell) (.cols (.cols .cell .cell) (.cols .cell (.cols (.cols (.rows (.cols .cell .cell) .cell) (.rows .cell (.cols .cell
  (.cols .cell .cell)))) (.cols (.rows (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell) (.rows .cell .cell))))))], []),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols .cell .cell))))], []),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell))], [(6660072, 1028918908, 0)]),
  ([(1, .cols .cell (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell (.cols .cell .cell)) .cell)))], [(6922190, 1033515617,
  0)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols (.cols (.rows .cell .cell) (.rows .cell (.cols .cell .cell))) .cell))))], [(7314623, 1049772612,
  0)]),
  ([(1, .cols .cell .cell)], []),
  ([(1, .cols .cell (.cols (.cols .cell (.cols .cell (.cols .cell (.rows .cell (.cols .cell .cell))))) .cell))], [(7707809, 1050830392, 0)]),
  ([(1, .cols .cell (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols (.cols (.rows .cell (.cols .cell .cell)) .cell) .cell) (.cols .cell
  .cell))))], [(7968830, 1058332999, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))], [(8363233, 1051670073, 0)])]

theorem run6_38Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 10 33 11 8 7 133119 0 6 1 64 104447 106495 [(0, 3), (0, 4), (0, 5), (0,
  6), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10)] [(11, 1)] run6_38Hard run6_38Cuts 23 32 = true := by decide +kernel

theorem run6_38Table : hardAll true 70 0 run6_38Hard = true := by decide +kernel

theorem run6_38Codes : codes true 70 0 run6_38Cuts = true := by decide +kernel

def run6_39Hard : List Nat := []

def run6_39Cuts : Marks := [([(1, .cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell .cell))) (.cols .cell .cell))], []),
  ([(1, .cols (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell (.rows .cell .cell))) (.cols (.cols .cell .cell) .cell)) .cell) (.cols (.cols .cell
  .cell) .cell))], []),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols .cell .cell))], []),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell))) (.cols .cell .cell)) (.cols .cell .cell))], [(5218543, 3186077007,
  0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) .cell) (.cols .cell (.cols .cell (.cols .cell .cell)))) (.cols .cell
  .cell))], []),
  ([(1, .cols (.cols (.cols (.cols (.cols (.rows .cell (.cols .cell .cell)) (.rows (.cols .cell .cell) .cell)) .cell) (.cols .cell (.cols (.rows .cell
  (.cols .cell .cell)) .cell))) (.cols .cell (.cols .cell (.cols .cell (.rows .cell .cell))))) (.cols .cell .cell))], [(5612378, 3195516639, 0),
  (5743019, 3187330787, 0), (5743490, 3195592493, 0), (5743794, 3198514293, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols (.rows (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols (.cols (.cols (.cols .cell (.cols .cell (.cols
  .cell .cell))) (.cols (.cols (.cols .gone .cell) (.cols .cell .cell)) .cell)) (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell))) (.cols
  (.cols .cell .cell) .cell))) (.rows (.cols .cell .cell) (.cols .cell .cell))) (.cols .cell (.rows (.cols .cell .cell) .cell))) (.cols (.cols .cell
  (.rows .cell (.cols .cell .cell))) (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell)) (.cols .cell (.cols .cell (.cols .cell (.cols .cell
  .cell)))))], [(6004743, 3102488383, 0), (6005721, 3195890748, 0)])]

theorem run6_39Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 9 33 11 8 7 133119 0 6 1 64 106495 108543 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (1, 9)] [(11, 1)] run6_39Hard run6_39Cuts 16 23 = true := by decide +kernel

theorem run6_39Table : hardAll true 70 0 run6_39Hard = true := by decide +kernel

theorem run6_39Codes : codes true 70 0 run6_39Cuts = true := by decide +kernel

def run6_40Hard : List Nat := []

def run6_40Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.cols (.rows (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols (.cols (.cols .cell .cell) (.cols (.cols
  .cell .cell) (.cols (.cols .gone .cell) (.cols .cell .cell)))) (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell))) .cell) (.rows (.cols
  (.cols (.cols .cell .cell) .cell) .cell) (.cols (.cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))) (.cols (.cols (.cols (.cols
  .cell .gone) (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell .cell))) (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell)
  .cell)))) (.cols (.rows (.cols .cell .cell) (.cols .cell .cell)) (.rows (.cols (.cols .cell .cell) .cell) .cell))) (.cols (.cols .cell (.rows (.cols
  (.cols .cell .cell) .cell) .cell)) (.cols (.rows .cell (.cols .cell .cell)) .cell))) (.cols (.cols .cell .cell) (.cols .cell .cell))) (.cols .cell
  .cell))], [(6135851, 955449861, 0), (6136447, 3189274593, 0), (6266945, 997242498, 0), (6266960, 3063252401, 0), (6266972, 3141617821, 0), (6266987,
  3151585546, 0), (6267014, 3159983251, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols (.rows .cell .cell) (.rows (.cols .cell (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols
  .cell (.cols (.cols .cell .gone) (.cols .cell .cell))) (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) .cell)))) (.cols .cell (.cols .cell
  (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)))))) (.cols (.rows (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols .cell
  .cell)) (.cols (.cols .cell (.cols (.cols .cell .cell) (.cols (.cols (.cols .cell .gone) (.cols .cell .cell)) (.cols .cell .cell)))) (.cols (.cols
  (.cols .cell .cell) .cell) .cell))) (.rows (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols (.cols .cell (.cols .cell (.cols (.cols (.cols
  .cell .cell) .cell) .cell))) .cell)))) (.cols (.cols .cell (.rows .cell (.cols .cell .cell))) .cell)) (.cols (.cols (.cols .cell .cell) .cell)
  .cell)) (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell .cell)))], [(6398062, 985902593, 0), (6398068, 932441541, 0), (6398069,
  3111085570, 0), (6529176, 3095420713, 0), (6530138, 3195781921, 0)])]

theorem run6_40Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 9 33 11 8 7 133119 0 6 1 64 106495 108543 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (1, 9)] [(11, 1)] run6_40Hard run6_40Cuts 23 25 = true := by decide +kernel

theorem run6_40Table : hardAll true 70 0 run6_40Hard = true := by decide +kernel

theorem run6_40Codes : codes true 70 0 run6_40Cuts = true := by decide +kernel

def run6_41Hard : List Nat := []

def run6_41Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.cols .cell (.rows .cell .cell)) (.cols (.rows (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) (.cols .cell
  (.cols .cell (.cols (.cols .gone .cell) (.cols .cell .cell)))))) .cell) (.rows (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell
  .cell)) (.cols (.cols .cell .cell) (.cols .cell (.cols (.cols .cell .cell) .cell)))) (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols (.cols
  .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell .gone))))) (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols (.cols
  .cell .cell) .cell)) (.cols .cell .cell)))))) (.cols (.cols (.rows (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell .cell)))
  (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell)) (.rows (.cols .cell .cell) .cell)) (.cols .cell .cell))) (.cols (.cols .cell .cell)
  (.cols .cell .cell))) (.cols .cell .cell))], [(6660279, 981635214, 0), (6660283, 922391876, 0), (6660284, 3111871307, 0), (6791388, 972607903, 0),
  (6791389, 963496990, 0), (6791390, 3081797299, 0), (6791396, 3133518752, 0), (6791404, 3143950634, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell (.cols (.rows (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell) (.rows (.cols (.cols (.cols .cell (.cols
  .cell .cell)) .cell) (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))) .cell))) (.cols (.cols (.rows (.cols (.cols (.cols (.cols (.cols
  (.cols .cell .gone) (.cols .cell .cell)) (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell (.cols .cell .cell)) .cell))
  (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell .cell) (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .gone .cell)
  .cell)) (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell .cell) .cell)))) (.rows (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell)
  (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)) .cell)))) (.cols (.rows .cell (.cols .cell (.cols (.cols .cell .cell) .cell)))
  .cell))) (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell))], [(6922431, 1015337613, 0), (6922483,
  995774319, 0), (6922496, 953667879, 0), (6922497, 3105397996, 0), (6922549, 3159783316, 0), (7053600, 975536544, 0), (7053602, 957071183, 0),
  (7053603, 3102922547, 0), (7054148, 3188585124, 0), (7054419, 3193349627, 0)])]

theorem run6_41Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 9 33 11 8 7 133119 0 6 1 64 106495 108543 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (1, 9)] [(11, 1)] run6_41Hard run6_41Cuts 25 27 = true := by decide +kernel

theorem run6_41Table : hardAll true 70 0 run6_41Hard = true := by decide +kernel

theorem run6_41Codes : codes true 70 0 run6_41Cuts = true := by decide +kernel

def run6_42Hard : List Nat := []

def run6_42Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.cols (.rows .cell .cell) .cell) (.cols .cell (.rows .cell .cell))) (.cols (.cols (.rows (.cols .cell (.cols (.cols
  .cell (.cols (.cols .cell .cell) .cell)) .cell)) .cell) (.rows (.cols (.cols (.cols (.cols .cell (.cols (.cols .cell .gone) (.cols .cell .cell)))
  (.cols (.cols .cell .cell) (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell)) (.cols (.cols .cell .cell) (.cols (.cols
  (.cols .cell (.cols .cell (.cols .cell .gone))) (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) (.cols .cell (.cols .cell .cell)))) (.cols
  (.cols .cell .cell) .cell))))) (.cols (.rows (.cols .cell .cell) (.cols (.cols .cell .cell) .cell)) (.rows .cell (.cols .cell .cell))))) (.cols
  (.cols (.cols .cell .cell) (.cols (.rows .cell (.cols .cell .cell)) .cell)) (.cols .cell (.cols (.rows .cell .cell) .cell)))) (.cols (.cols .cell
  (.cols .cell (.cols .cell .cell))) .cell))], [(7184661, 1010899463, 0), (7184707, 967325848, 0), (7184708, 949307938, 0), (7184738, 3153289568, 0),
  (7315814, 3098311575, 0), (7315916, 3167918722, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell (.cols (.rows .cell (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell))) (.rows (.cols .cell .cell)
  .cell))) (.cols (.cols (.rows .cell .cell) (.rows (.cols .cell .cell) .cell)) (.cols (.rows (.cols (.cols (.cols (.cols .cell (.cols .cell (.cols
  .cell .cell))) (.cols (.cols (.cols .gone .cell) .cell) (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell)) (.cols (.cols
  (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)) .cell) (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols
  (.cols .gone .cell) (.cols .cell .cell)) (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell)))) (.rows (.cols (.cols .cell (.cols .cell .cell))
  .cell) (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell (.cols .cell .cell)) .cell)))))) (.cols (.cols (.cols (.rows .cell (.cols .cell
  .cell)) .cell) (.cols .cell (.rows .cell .cell))) (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell)))], [(7446914,
  983208305, 0), (7446919, 3097320753, 0), (7446920, 3114984579, 0), (7578023, 952674758, 0), (7578026, 3123493131, 0), (7578041, 3146861813, 0)])]

theorem run6_42Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 9 33 11 8 7 133119 0 6 1 64 106495 108543 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (1, 9)] [(11, 1)] run6_42Hard run6_42Cuts 27 29 = true := by decide +kernel

theorem run6_42Table : hardAll true 70 0 run6_42Hard = true := by decide +kernel

theorem run6_42Codes : codes true 70 0 run6_42Cuts = true := by decide +kernel

def run6_43Hard : List Nat := []

def run6_43Cuts : Marks := [([(1, .cols (.cols (.cols (.cols .cell (.cols .cell (.rows (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell))) (.cols (.cols .cell (.rows (.cols
  (.cols .cell (.cols .cell .cell)) .cell) (.cols .cell (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell)))) (.cols (.rows (.cols .cell
  (.cols (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)) .cell)) (.cols (.cols .cell .cell) .cell)) (.rows (.cols (.cols (.cols .cell
  (.cols (.cols (.cols .cell .gone) (.cols .cell .cell)) (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell)) (.cols (.cols
  .cell (.cols .cell (.cols (.cols .cell .cell) (.cols .cell .cell)))) (.cols (.cols .cell (.cols (.cols (.cols .cell .gone) (.cols .cell .cell))
  (.cols .cell .cell))) (.cols (.cols (.cols .cell .cell) .cell) .cell))))))) (.cols (.cols (.cols (.rows (.cols .cell (.cols .cell .cell)) (.cols
  (.cols .cell .cell) .cell)) (.rows (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell .cell))) (.cols .cell .cell)) (.cols
  .cell .cell))) (.cols (.cols .cell .cell) .cell))], [(7709128, 3096828909, 0), (7709135, 3136338912, 0), (7839834, 1036704965, 0), (7840231,
  960339324, 0), (7840232, 3096884111, 0), (7840903, 3190955533, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols .cell (.cols (.rows (.cols (.cols .cell (.cols (.cols .cell (.cols
  .cell .cell)) .cell)) .cell) .cell) (.rows (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell) (.cols (.cols .cell (.cols .cell (.cols
  .cell .cell))) .cell)))))) (.cols (.cols (.cols (.cols (.rows (.cols (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell
  .cell))) (.cols (.cols (.cols .gone .cell) (.cols .cell .cell)) (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell)) (.cols (.cols .cell (.cols
  .cell .cell)) .cell)) (.rows (.cols .cell .cell) (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols (.cols .gone .cell) .cell) .cell))
  (.cols (.cols .cell .cell) .cell)))) (.cols (.rows (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) (.rows (.cols .cell .cell) (.cols .cell
  .cell)))) (.cols (.cols (.rows .cell .cell) .cell) .cell)) (.cols .cell .cell))) (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)))],
  [(7970980, 1035335662, 0), (7971331, 982615122, 0), (7971332, 979412935, 0), (7971335, 952888677, 0), (8102426, 995338368, 0), (8102437, 971369296,
  0), (8102439, 3096516098, 0), (8102459, 3148399995, 0), (8103642, 3198400907, 0)])]

theorem run6_43Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 9 33 11 8 7 133119 0 6 1 64 106495 108543 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (0, 6), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9)] [(11, 1)] run6_43Hard run6_43Cuts 29 31 = true := by decide +kernel

theorem run6_43Table : hardAll true 70 0 run6_43Hard = true := by decide +kernel

theorem run6_43Codes : codes true 70 0 run6_43Cuts = true := by decide +kernel

def run6_44Hard : List Nat := []

def run6_44Cuts : Marks := [([(1, .cols (.cols (.cols .cell (.cols .cell (.cols (.cols .cell .cell) (.cols (.rows (.cols (.cols .cell .cell) .cell) .cell) (.rows .cell
  .cell))))) (.cols (.cols (.cols (.cols (.rows .cell .cell) (.rows (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols .cell (.cols .cell
  .cell)))) (.cols (.rows (.cols (.cols (.cols .cell (.cols (.cols .cell .cell) (.cols .cell .gone))) (.cols (.cols (.cols .cell .cell) .cell) .cell))
  (.cols (.cols .cell .cell) .cell)) (.cols .cell (.cols (.cols .cell .cell) (.cols .cell .cell)))) (.rows (.cols .cell .cell) (.cols (.cols (.cols
  .cell (.cols (.cols .cell .gone) (.cols .cell .cell))) (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell))) (.cols (.cols (.cols .cell
  .cell) .cell) (.cols .cell .cell)))))) (.cols (.cols (.rows (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols .cell .cell)) .cell) (.cols .cell
  .cell))) (.cols (.cols (.cols (.rows .cell .cell) .cell) .cell) .cell))) (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols .cell
  .cell))))], [(8233193, 1035169537, 0), (8233542, 3095671697, 0), (8233555, 3143436079, 0), (8233937, 3184593208, 0), (8233950, 3185050728, 0),
  (8364475, 1026550867, 0), (8364511, 1024113678, 0), (8364642, 975484840, 0), (8364644, 955787342, 0), (8364645, 3104790704, 0), (8365187,
  3188759025, 0)])]

theorem run6_44Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 8 33 11 8 7 133119 0 6 1 64 106495 108543 [(0, 0), (0, 1), (0, 2), (0,
  3), (0, 4), (0, 5), (1, 5), (1, 6), (1, 7), (1, 8)] [(11, 1)] run6_44Hard run6_44Cuts 31 32 = true := by decide +kernel

theorem run6_44Table : hardAll true 70 0 run6_44Hard = true := by decide +kernel

theorem run6_44Codes : codes true 70 0 run6_44Cuts = true := by decide +kernel

def run6_45Hard : List Nat := []

def run6_45Cuts : Marks := [([(1, .cols (.cols .cell .cell) (.cols .cell .cell)), (2, .cols .cell .cell)], [(4304559, 3214403710, 1), (4305425, 3216887161, 0)]),
  ([(2, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols .cell .cell), (2, .cols .cell .cell)], []),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols (.cols .cell .cell) .cell)], [(5090681, 3213058438, 1)]),
  ([(2, .cols .cell (.cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))) .cell))], []),
  ([(1, .cols .cell .cell), (2, .cols .cell .cell)], [(5613898, 3207145842, 1)]),
  ([(1, .cols (.cols (.cols .cell .cell) .cell) .cell), (2, .cols (.cols .cell .cell) .cell)], [(6008531, 3213451614, 1)]),
  ([(1, .cols .cell .cell), (2, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols .cell .cell), (2, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols (.cols .cell .cell) .cell)], [(6662533, 3206230004, 1), (6793382, 3204995383, 1)]),
  ([(2, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols (.cols .cell .cell) (.cols .cell .cell))], [(7319233, 3212511362, 1), (7319655, 3213862028, 0)]),
  ([(1, .cols .cell .cell), (2, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols .cell .cell), (2, .cols (.cols (.cols (.cols .cell (.cols .cell (.cols .cell (.rows .cell .cell)))) .cell) .cell) (.cols .cell .cell))],
  []),
  ([(1, .cols (.cols (.cols .cell .cell) .cell) .cell), (2, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols (.cols .cell .cell) (.cols .cell .cell)), (2, .cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell))], [(8235858,
  3206886493, 1), (8366265, 3202432509, 1), (8366338, 3203142766, 1)])]

theorem run6_45Sweep : Plane.slim ⟨100, 544, 250, 136, 11, 17, 684, byParts⟩ 7 11 33 11 8 7 133119 0 6 1 64 108543 112639 [(0, 5), (1, 5), (1, 6), (1,
  7), (1, 8), (1, 9), (1, 10), (1, 11)] [(11, 2)] run6_45Hard run6_45Cuts 16 32 = true := by decide +kernel

theorem run6_45Table : hardAll true 70 0 run6_45Hard = true := by decide +kernel

theorem run6_45Codes : codes true 70 0 run6_45Cuts = true := by decide +kernel

end AsIf.Digamma
