import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades left62, far64. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def left62_7Hard : List Nat := [8006140]

def left62_7Cuts : Marks := [([(13, .cols (.cols .cell .cell) .cell), (16, .cols .cell .cell)], [(7350871, 1050702581, 31), (7387474, 1050373174, 29), (7389477, 1050355155, 28),
  (7394912, 1050306261, 28), (7451629, 1049796293, 25), (7513412, 1049241279, 21), (7515948, 1049218508, 21), (7547799, 1048932582, 19), (7571748,
  1048717675, 17), (7606966, 1048227528, 15), (7607609, 1048215996, 15), (7627706, 1047855576, 14), (7638038, 1047670317, 13), (7654947, 1047367174,
  12), (7656473, 1047339819, 12), (7659506, 1047285451, 12), (7685158, 1046825700, 10), (7693975, 1046667706, 10), (7739970, 1045843746, 7), (7802577,
  1044722782, 3), (7806377, 1044654763, 3), (7849803, 1043877611, 0)]),
  ([(4, .cols .cell .cell), (5, .cols .cell .cell), (6, .cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols .cell .cell)) (.cols .cell
  .cell)), (10, .cols .cell .cell), (15, .cols .cell .cell), (17, .cols .cell .cell), (20, .cols (.cols .cell .cell) .cell), (21, .cols .cell .cell),
  (29, .cols (.cols .cell .cell) .cell)], [(7876810, 1043394426, 31), (7915418, 1042703844, 28), (7915791, 1042697173, 28), (7921387, 1042597092, 28),
  (7923171, 1042565187, 28), (7928265, 1042474087, 28), (7931132, 1042422817, 27), (8023148, 1040777708, 22), (8047455, 1040343253, 20), (8072182,
  1039615275, 19), (8075626, 1039492179, 19), (8078070, 1039404827, 18), (8096190, 1038757205, 17), (8100984, 1038585870, 17), (8114800, 1038092107,
  16), (8120240, 1037897693, 16), (8121272, 1037860813, 16), (8131380, 1037499584, 15), (8143153, 1037078863, 14), (8144526, 1037029797, 14),
  (8154946, 1036657437, 14), (8180181, 1035755685, 12), (8198721, 1035093191, 11), (8206649, 1034809903, 11), (8216103, 1034472087, 10), (8219122,
  1034364211, 10), (8227328, 1034070992, 9), (8237685, 1033700914, 9), (8239936, 1033620482, 9), (8256391, 1033032510, 8), (8282371, 1032104184, 6),
  (8302349, 1030981839, 5), (8315179, 1030064917, 4), (8323563, 1029465730, 3), (8330499, 1028970021, 3), (8333328, 1028767834, 3), (8338463,
  1028400836, 3), (8345026, 1027931775, 2), (8345650, 1027887177, 2), (8360286, 1026841108, 1), (8366760, 1026378386, 1), (8379770, 1025448489, 0)])]

theorem left62_7Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 356, fromSum⟩ .left 14 5 8 3 62 19 14 14 [(0, 9), (0, 10), (0, 11), (0, 12), (0, 13),
  (0, 14)] left62_7Hard left62_7Cuts 14 16 = true := by decide +kernel

theorem left62_7Table : hardAll true 62 0 left62_7Hard = true := by decide +kernel

theorem left62_7Codes : codes true 62 0 left62_7Cuts = true := by decide +kernel

def far64_0Hard : List Nat := []

def far64_0Cuts : Marks := [([], [(250040, 3204938572, 16), (465056, 3204097329, 3), (499839, 3203886311, 1)]),
  ([], [(713475, 3202615820, 20), (748432, 3202412004, 18), (899897, 3201541608, 9)])]

theorem far64_0Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 8 3 64 19 14 14 [(0, 14)] far64_0Hard far64_0Cuts 0 2 = true
  := by decide +kernel

theorem far64_0Table : hardAll false 64 0 far64_0Hard = true := by decide +kernel

theorem far64_0Codes : codes false 64 0 far64_0Cuts = true := by decide +kernel

def far64_1Hard : List Nat := []

def far64_1Cuts : Marks := [([], [(1556319, 3197990311, 1)]),
  ([], [(1941801, 3196050111, 9), (1959425, 3195877965, 8)])]

theorem far64_1Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 8 3 64 19 14 14 [(0, 14)] far64_1Hard far64_1Cuts 2 4 = true
  := by decide +kernel

theorem far64_1Table : hardAll false 64 0 far64_1Hard = true := by decide +kernel

theorem far64_1Codes : codes false 64 0 far64_1Cuts = true := by decide +kernel

def far64_2Hard : List Nat := []

def far64_2Cuts : Marks := [([], [(2529004, 3190524014, 5), (2581085, 3190053708, 2)]),
  ([], [(2722467, 3188792271, 25), (2745771, 3188586458, 24), (3038748, 3184425184, 6), (3109443, 3183226657, 2)])]

theorem far64_2Sweep : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 354, byValue 26⟩ .far 14 5 8 3 64 19 14 14 [(0, 14)] far64_2Hard far64_2Cuts 4 6 = true
  := by decide +kernel

theorem far64_2Table : hardAll false 64 0 far64_2Hard = true := by decide +kernel

theorem far64_2Codes : codes false 64 0 far64_2Cuts = true := by decide +kernel

end AsIf.Digamma
