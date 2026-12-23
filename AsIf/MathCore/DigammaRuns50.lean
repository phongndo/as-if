import AsIf.MathCore.DigammaCodes
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run16, run17. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run16_12Hard : List Nat := []

def run16_12Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run16_12Sweep : Plane.slim ⟨100, 204, 246, 134, 11, 7, 344, byParts⟩ 7 2 33 11 7 7 262023 0 16 11 65536 75 95 [(11, 2)] [(2, 5)] run16_12Hard
  run16_12Cuts 8 16 = true := by decide +kernel

theorem run16_12Table : hardAll true 80 0 run16_12Hard = true := by decide +kernel

theorem run16_12Codes : codes true 80 0 run16_12Cuts = true := by decide +kernel

def run16_13Hard : List Nat := [3489648]

def run16_13Cuts : Marks := [([], [(2193892, 1089459236, 6)]),
  ([], []),
  ([], [(2769264, 1081254475, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3703904, 1090848795, 7)]),
  ([(1, .cols .cell .cell), (8, .cols .cell (.cols .cell .cell))], [])]

theorem run16_13Sweep : Plane.slim ⟨100, 204, 246, 134, 11, 7, 344, byParts⟩ 7 2 33 11 7 7 262023 0 16 11 65536 95 113 [(11, 0), (11, 1), (11, 2)]
  [(2, 1), (1, 7)] run16_13Hard run16_13Cuts 8 16 = true := by decide +kernel

theorem run16_13Table : hardAll true 80 0 run16_13Hard = true := by decide +kernel

theorem run16_13Codes : codes true 80 0 run16_13Cuts = true := by decide +kernel

def run16_14Hard : List Nat := [2165746, 3982834]

def run16_14Cuts : Marks := [([], []),
  ([(1, .rows .cell (.rows .cell (.rows (.rows (.rows (.rows (.rows (.rows .cell (.rows .cell (.rows .cell .cell))) .cell) .cell) .cell) .cell)
  .cell)))], []),
  ([], []),
  ([], []),
  ([], [(3238770, 1076412274, 2)]),
  ([], []),
  ([], []),
  ([], [])]

theorem run16_14Sweep : Plane.slim ⟨100, 204, 246, 134, 11, 7, 344, byParts⟩ 7 1 33 11 7 7 262023 0 16 11 65536 113 117 [(1, 0), (2, 0), (3, 0), (4,
  0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (11, 1)] [(1, 1), (0, 2)] run16_14Hard run16_14Cuts 8 16 = true := by decide +kernel

theorem run16_14Table : hardAll true 80 0 run16_14Hard = true := by decide +kernel

theorem run16_14Codes : codes true 80 0 run16_14Cuts = true := by decide +kernel

def run16_15Hard : List Nat := []

def run16_15Cuts : Marks := [([(1, .rows (.rows .cell (.rows (.rows (.rows .cell (.rows .cell .cell)) (.rows .cell .cell)) (.rows .cell .cell))) (.rows (.rows .cell .cell) (.rows
  .cell (.rows (.rows .cell .cell) (.rows (.rows .cell .cell) .cell)))))], [(2137589, 3171874600, 0), (2198773, 3169743841, 0), (2220149, 3168660994,
  0), (2220405, 3168648039, 0), (2311029, 3164081500, 0), (2331893, 3163035643, 0), (2346229, 3162131175, 0)])]

theorem run16_15Sweep : Plane.slim ⟨100, 204, 246, 134, 11, 7, 344, byParts⟩ 7 0 33 11 7 7 262023 0 16 11 65536 117 118 [(5, 0), (6, 0), (7, 0), (8,
  0), (9, 0)] [(0, 1)] run16_15Hard run16_15Cuts 8 9 = true := by decide +kernel

theorem run16_15Table : hardAll true 80 0 run16_15Hard = true := by decide +kernel

theorem run16_15Codes : codes true 80 0 run16_15Cuts = true := by decide +kernel

def run16_16Hard : List Nat := [2510197, 2511477]

def run16_16Cuts : Marks := [([(1, .rows (.rows (.rows (.rows .cell .cell) .cell) (.rows (.rows (.rows (.rows (.rows .cell (.rows (.rows (.rows .cell .cell) .cell) .cell)) .cell)
  (.rows .cell .cell)) (.rows (.rows (.rows .cell (.rows .cell (.rows .cell .cell))) (.rows .cell (.rows (.rows .cell .cell) .cell))) .cell)) (.rows
  (.rows .cell (.rows (.rows .cell .cell) (.rows (.rows .cell .cell) .cell))) (.rows (.rows .cell (.rows (.rows (.rows .cell .cell) .cell) .cell))
  (.rows .cell (.rows .cell (.rows .cell (.rows .cell (.rows .cell (.rows .cell .cell)))))))))) (.rows (.rows (.rows (.rows (.rows (.rows (.rows .cell
  .cell) .cell) (.rows .cell .cell)) (.rows (.rows .cell (.rows (.rows .cell .cell) (.rows .cell (.rows .cell .cell)))) (.rows .cell (.rows .cell
  (.rows (.rows .cell (.rows .cell .cell)) (.rows .cell .cell)))))) (.rows (.rows (.rows (.rows (.rows .cell .cell) .cell) .gone) (.rows .gone (.rows
  .gone (.rows (.rows (.rows .gone .cell) .cell) .cell)))) (.rows (.rows (.rows .cell (.rows .cell (.rows .cell (.rows .cell .cell)))) (.rows (.rows
  (.rows .cell .cell) .cell) .cell)) (.rows (.rows .cell .cell) (.rows (.rows .cell (.rows .cell .cell)) (.rows (.rows .cell .cell) .cell)))))) (.rows
  (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell) (.rows (.rows (.rows .cell (.rows (.rows .cell (.rows .cell .cell)) (.rows .cell .cell)))
  (.rows (.rows .cell .cell) .cell)) (.rows .cell .cell))) (.rows (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell) .cell) (.rows .cell (.rows
  .cell .cell))))) (.rows (.rows (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell) .cell) (.rows (.rows .cell .cell) (.rows .cell .cell))) (.rows
  (.rows .cell (.rows .cell .cell)) (.rows .cell .cell)))))], [(2359925, 3160762127, 0), (2380277, 3158730966, 0), (2390645, 3157697699, 0), (2404085,
  3156359756, 0), (2421237, 3154654705, 0), (2429813, 3153489780, 0), (2432629, 3152930873, 0), (2438389, 3151788107, 0), (2444661, 3150544453, 0),
  (2445173, 3150442963, 0), (2445301, 3150417591, 0), (2447733, 3149935580, 0), (2447861, 3149910214, 0), (2448373, 3149808752, 0), (2462709,
  3146969789, 0), (2473717, 3143856828, 0), (2475893, 3142996529, 0), (2478453, 3141984631, 0), (2478837, 3141832867, 0), (2479093, 3141731694, 0),
  (2480501, 3141175285, 0), (2482805, 3140264953, 0), (2486005, 3139000923, 0), (2488053, 3138192139, 0), (2490485, 3137124420, 0), (2490997,
  3136720166, 0), (2491509, 3136315931, 0), (2492021, 3135911715, 0), (2492533, 3135507519, 0), (2494837, 3133688868, 0), (2495221, 3133385796, 0),
  (2497141, 3131870601, 0), (2500085, 3129547822, 0), (2500469, 3129244897, 0), (2501109, 3128529306, 0), (2501493, 3127923513, 0), (2502261,
  3126711991, 0), (2502389, 3126510079, 0), (2502645, 3126106263, 0), (2505717, 3121261200, 0), (2505845, 3121059352, 0), (2506485, 3119538119, 0),
  (2506741, 3118730788, 0), (2506869, 3118327130, 0), (2507125, 3117519829, 0), (2507509, 3116308911, 0), (2508021, 3114694422, 0), (2508917,
  3111564926, 0), (2509045, 3110757771, 0), (2509173, 3109950626, 0), (2509301, 3109143490, 0), (2509429, 3108336364, 0), (2509557, 3107529247, 0),
  (2509685, 3106722140, 0), (2509813, 3105915042, 0), (2509941, 3105107953, 0), (2510069, 3104300874, 0), (2510325, 3101588529, 0), (2510453,
  3099974428, 0), (2510581, 3098360346, 0), (2510709, 3096746283, 0), (2510837, 3094868126, 0), (2510965, 3091640075, 0), (2511093, 3088412063, 0),
  (2511221, 3083360432, 0), (2511349, 3075189981, 0), (2511605, 926833250, 0), (2511733, 935440015, 0), (2511861, 940709841, 0), (2511989, 943937588,
  0), (2512117, 947165297, 0), (2512245, 949152836, 0), (2512373, 950766653, 0), (2512501, 952380451, 0), (2512629, 953994230, 0), (2512757,
  955607990, 0), (2512885, 956761521, 0), (2513013, 957568382, 0), (2513141, 958375234, 0), (2513269, 959182076, 0), (2513397, 959988909, 0),
  (2513525, 960795732, 0), (2513653, 961602545, 0), (2513781, 962409350, 0), (2513909, 963216144, 0), (2514037, 964022930, 0), (2514165, 964759813,
  0), (2514933, 967180041, 0), (2515317, 968390091, 0), (2516085, 970810063, 0), (2517109, 973557478, 0), (2517365, 973960749, 0), (2517749,
  974565640, 0), (2518261, 975372127, 0), (2519669, 977589771, 0), (2520181, 978396116, 0), (2520565, 979000849, 0), (2521333, 980210254, 0),
  (2521461, 980411813, 0), (2521717, 980814924, 0), (2521845, 981016476, 0), (2522101, 981419572, 0), (2525301, 983962311, 0), (2527093, 985372603,
  0), (2530549, 988091800, 0), (2532213, 989400737, 0), (2534005, 990332940, 0), (2534261, 990433603, 0), (2539253, 992396041, 0), (2539765,
  992597266, 0), (2540021, 992697874, 0), (2540405, 992848784, 0), (2544117, 994307298, 0), (2545909, 995011230, 0), (2550901, 996971578, 0),
  (2552437, 997574583, 0), (2560629, 999516764, 0), (2564213, 1000219578, 0), (2572917, 1001925455, 0), (2575349, 1002401855, 0), (2577397,
  1002802951, 0), (2581621, 1003629978, 0), (2586357, 1004556871, 0), (2587509, 1004782270, 0), (2589813, 1005232999, 0), (2596341, 1006509551, 0),
  (2617973, 1008683620, 0)])]

theorem run16_16Sweep : Plane.slim ⟨100, 204, 246, 134, 11, 7, 344, byParts⟩ 7 0 33 11 7 7 262023 0 16 11 65536 117 118 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0)] [(0, 1)] run16_16Hard run16_16Cuts 9 10 = true := by decide +kernel

theorem run16_16Table : hardAll true 80 0 run16_16Hard = true := by decide +kernel

theorem run16_16Codes1 : codes true 80 0 (someMarks 0 43 run16_16Cuts) = true := by decide +kernel

theorem run16_16Codes2 : codes true 80 0 (someMarks 43 86 run16_16Cuts) = true := by decide +kernel

theorem run16_16Codes3 : codes true 80 0 (someMarks 86 127 run16_16Cuts) = true := by decide +kernel

theorem run16_16Codes : codes true 80 0 run16_16Cuts = true := codes_whole (codes_join (codes_join run16_16Codes1 run16_16Codes2) run16_16Codes3) (by decide +kernel)

def run16_17Hard : List Nat := []

def run16_17Cuts : Marks := [([(1, .rows (.rows (.rows (.rows .cell .cell) (.rows (.rows .cell .cell) (.rows .cell (.rows .cell (.rows .cell (.rows .cell .cell)))))) (.rows
  (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell) .cell) .cell)) (.rows (.rows (.rows .cell .cell) .cell) (.rows .cell (.rows (.rows (.rows
  .cell (.rows .cell .cell)) .cell) .cell))))], [(2633589, 1010205943, 0), (2633973, 1010243349, 0), (2646901, 1011501959, 0), (2654453, 1012236503,
  0), (2658805, 1012659573, 0), (2666613, 1013418190, 0), (2684277, 1015077001, 0), (2690293, 1015368606, 0), (2692341, 1015467840, 0), (2763893,
  1018923364, 0), (2768757, 1019157459, 0), (2774517, 1019434546, 0), (2779253, 1019662267, 0), (2804085, 1020854680, 0), (2816117, 1021431496, 0),
  (2824437, 1021829996, 0), (2830453, 1022117958, 0), (2854645, 1023274376, 0), (2859765, 1023464489, 0)]),
  ([(1, .rows (.rows (.rows .cell .cell) (.rows .cell .cell)) .cell)], [(2886773, 1024108241, 0), (2903285, 1024501057, 0), (2930549, 1025148403, 0),
  (2942837, 1025439655, 0), (2965621, 1025978849, 0), (2971381, 1026114992, 0), (2993141, 1026628684, 0), (3007733, 1026972610, 0), (3029493,
  1027484664, 0), (3106037, 1029278172, 0)]),
  ([(1, .rows (.rows .cell (.rows (.rows .cell (.rows .cell .cell)) (.rows .cell .cell))) (.rows (.rows .cell .cell) .cell))], [(3196917, 1031392143,
  0), (3264117, 1032371719, 0), (3347445, 1033328082, 0)]),
  ([(1, .rows (.rows .cell (.rows .cell .cell)) .cell)], [(3428853, 1034255874, 0), (3465333, 1034669557, 0), (3480693, 1034843360, 0), (3507573,
  1035146973, 0), (3517045, 1035253796, 0)]),
  ([], []),
  ([(1, .rows .cell (.rows .cell .cell))], [(3947253, 1040018128, 0), (4009077, 1040438249, 0)])]

theorem run16_17Sweep : Plane.slim ⟨100, 204, 246, 134, 11, 7, 344, byParts⟩ 7 0 33 11 7 7 262023 0 16 11 65536 117 118 [(3, 0), (4, 0), (5, 0), (6,
  0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0)] [(0, 1)] run16_17Hard run16_17Cuts 10 16 = true := by decide +kernel

theorem run16_17Table : hardAll true 80 0 run16_17Hard = true := by decide +kernel

theorem run16_17Codes : codes true 80 0 run16_17Cuts = true := by decide +kernel

def run16_18Hard : List Nat := []

def run16_18Cuts : Marks := [([], []),
  ([], []),
  ([], [(2824951, 3223782058, 8)]),
  ([], []),
  ([], [(3162231, 3223657763, 8), (3397246, 3260158628, 1)]),
  ([], []),
  ([], []),
  ([], [(4115190, 3213276620, 9), (4165114, 3239769952, 5)])]

theorem run16_18Sweep : Plane.slim ⟨100, 204, 246, 134, 11, 7, 344, byParts⟩ 7 0 33 11 7 7 262023 0 16 11 65536 118 128 [(11, 0)] [(0, 10)]
  run16_18Hard run16_18Cuts 8 16 = true := by decide +kernel

theorem run16_18Table : hardAll true 80 0 run16_18Hard = true := by decide +kernel

theorem run16_18Codes : codes true 80 0 run16_18Cuts = true := by decide +kernel

def run16_19Hard : List Nat := []

def run16_19Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(5763841, 1124832881, 12)]),
  ([], [(5992838, 1107508153, 7)]),
  ([], [])]

theorem run16_19Sweep : Plane.slim ⟨100, 204, 246, 134, 11, 7, 344, byParts⟩ 7 1 33 11 7 7 262023 0 16 11 65536 1 15 [(11, 0), (11, 1)] [(0, 12), (1,
  1)] run16_19Hard run16_19Cuts 16 24 = true := by decide +kernel

theorem run16_19Table : hardAll true 80 0 run16_19Hard = true := by decide +kernel

theorem run16_19Codes : codes true 80 0 run16_19Cuts = true := by decide +kernel

def run16_20Hard : List Nat := [4825627]

def run16_20Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run16_20Sweep : Plane.slim ⟨100, 204, 246, 134, 11, 7, 344, byParts⟩ 7 2 33 11 7 7 262023 0 16 11 65536 15 35 [(11, 1), (11, 2)] [(1, 6), (2,
  2)] run16_20Hard run16_20Cuts 16 24 = true := by decide +kernel

theorem run16_20Table : hardAll true 80 0 run16_20Hard = true := by decide +kernel

theorem run16_20Codes : codes true 80 0 run16_20Cuts = true := by decide +kernel

def run16_21Hard : List Nat := []

def run16_21Cuts : Marks := [([], []),
  ([], [(4651058, 1095400749, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run16_21Sweep : Plane.slim ⟨100, 204, 246, 134, 11, 7, 344, byParts⟩ 7 2 33 11 7 7 262023 0 16 11 65536 35 55 [(11, 2)] [(2, 5)] run16_21Hard
  run16_21Cuts 16 24 = true := by decide +kernel

theorem run16_21Table : hardAll true 80 0 run16_21Hard = true := by decide +kernel

theorem run16_21Codes : codes true 80 0 run16_21Cuts = true := by decide +kernel

def run16_22Hard : List Nat := []

def run16_22Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [(5217854, 1094428515, 3)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run16_22Sweep : Plane.slim ⟨100, 204, 246, 134, 11, 7, 344, byParts⟩ 7 3 33 11 7 7 262023 0 16 11 65536 55 79 [(11, 2), (11, 3)] [(3, 2), (2,
  2)] run16_22Hard run16_22Cuts 16 24 = true := by decide +kernel

theorem run16_22Table : hardAll true 80 0 run16_22Hard = true := by decide +kernel

theorem run16_22Codes : codes true 80 0 run16_22Cuts = true := by decide +kernel

def run16_23Hard : List Nat := [5741406]

def run16_23Cuts : Marks := [([], []),
  ([], []),
  ([(1, .cols .cell .cell)], []),
  ([(1, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run16_23Sweep : Plane.slim ⟨100, 204, 246, 134, 11, 7, 344, byParts⟩ 7 2 33 11 7 7 262023 0 16 11 65536 79 101 [(11, 0), (11, 1), (11, 2)]
  [(2, 5), (1, 1)] run16_23Hard run16_23Cuts 16 24 = true := by decide +kernel

theorem run16_23Table : hardAll true 80 0 run16_23Hard = true := by decide +kernel

theorem run16_23Codes : codes true 80 0 run16_23Cuts = true := by decide +kernel

def run17_0Hard : List Nat := []

def run17_0Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run17_0Sweep : Plane.slim ⟨100, 170, 200, 111, 10, 6, 310, byParts⟩ 6 0 33 10 5 6 131009 0 17 11 131072 1 13 [(11, 0)] [(0, 12)] run17_0Hard
  run17_0Cuts 0 16 = true := by decide +kernel

theorem run17_0Table : hardAll true 81 0 run17_0Hard = true := by decide +kernel

theorem run17_0Codes : codes true 81 0 run17_0Cuts = true := by decide +kernel

end AsIf.Digamma
