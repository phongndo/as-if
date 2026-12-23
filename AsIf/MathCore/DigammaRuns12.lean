import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run3, run4. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run3_35Hard : List Nat := []

def run3_35Cuts : Marks := [([], []),
  ([], [(1930854, 3227257976, 6), (1952496, 3230559012, 3)]),
  ([(4, .cols .cell .cell)], [(2993994, 3229605114, 4)]),
  ([], [(4028463, 3226595944, 6), (4079604, 3234357749, 0)]),
  ([(3, .cols .cell .cell)], [(5086553, 3228011714, 5), (5112133, 3231735916, 1)]),
  ([], []),
  ([], [(7168587, 3224740662, 6)]),
  ([(3, .cols .cell .cell), (4, .cols (.cols .cell .cell) .cell)], [])]

theorem run3_35Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 13 33 10 11 5 8192 9 3 0 8 876543 933887 [(0, 11), (0, 12), (0, 13)]
  [(13, 7)] run3_35Hard run3_35Cuts 0 8 = true := by decide +kernel

theorem run3_35Table : hardAll true 67 0 run3_35Hard = true := by decide +kernel

theorem run3_35Codes : codes true 67 0 run3_35Cuts = true := by decide +kernel

def run3_36Hard : List Nat := [975749]

def run3_36Cuts : Marks := [([(5, .cols (.cols .cell .cell) .cell)], []),
  ([(5, .cols (.cols .cell .cell) .cell)], []),
  ([(5, .cols .cell (.cols .cell .cell))], [(3043107, 3236869827, 5), (3076673, 3242753209, 1)]),
  ([(4, .cols .cell .cell)], [(4114682, 3240517966, 2)]),
  ([], []),
  ([], [(6185919, 3235768999, 5)]),
  ([(5, .cols .cell (.cols .cell .cell))], []),
  ([], [])]

theorem run3_36Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 13 33 10 11 5 8192 9 3 0 8 933887 987135 [(0, 11), (0, 12), (0, 13)]
  [(13, 6), (12, 1)] run3_36Hard run3_36Cuts 0 8 = true := by decide +kernel

theorem run3_36Table : hardAll true 67 0 run3_36Hard = true := by decide +kernel

theorem run3_36Codes : codes true 67 0 run3_36Cuts = true := by decide +kernel

def run3_37Hard : List Nat := []

def run3_37Cuts : Marks := [([(10, .cols .cell .cell)], []),
  ([(4, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(2036119, 3244967708, 11)]),
  ([(4, .cols (.cols (.cols .cell (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell))) .cell) .cell), (10, .cols .cell .cell)], []),
  ([], [(4139736, 3246665297, 10)]),
  ([], [(5194203, 3247853584, 8)]),
  ([], []),
  ([], []),
  ([], [(8351892, 3251446703, 5), (8358295, 3254619844, 3), (8362528, 3256175105, 1)])]

theorem run3_37Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 12 33 10 11 5 8192 9 3 0 8 987135 1026047 [(0, 4), (0, 5), (0, 6), (0,
  7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12)] [(12, 7), (11, 5)] run3_37Hard run3_37Cuts 0 8 = true := by decide +kernel

theorem run3_37Table : hardAll true 67 0 run3_37Hard = true := by decide +kernel

theorem run3_37Codes : codes true 67 0 run3_37Cuts = true := by decide +kernel

def run3_38Hard : List Nat := []

def run3_38Cuts : Marks := [([], [(1032431, 3262813731, 16)]),
  ([], []),
  ([(16, .cols (.cols .cell .cell) .cell)], [(3125822, 3259543820, 18)]),
  ([], [(4173206, 3258740811, 19)]),
  ([], []),
  ([(16, .cols .cell .cell)], [(6282504, 3269778644, 9), (6284849, 3273392926, 5)]),
  ([], []),
  ([(5, .cols (.cols .cell .cell) .cell)], [(8374613, 3264227367, 14)])]

theorem run3_38Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 11 33 10 11 5 8192 9 3 0 8 1026047 1044735 [(0, 7), (0, 8), (0, 9), (0,
  10), (0, 11)] [(11, 3), (10, 8), (9, 8), (8, 1)] run3_38Hard run3_38Cuts 0 8 = true := by decide +kernel

theorem run3_38Table : hardAll true 67 0 run3_38Hard = true := by decide +kernel

theorem run3_38Codes : codes true 67 0 run3_38Cuts = true := by decide +kernel

def run3_39Hard : List Nat := []

def run3_39Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7338966, 3296016965, 11)]),
  ([], [])]

theorem run3_39Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 8 33 10 11 5 8192 9 3 0 8 1044735 1048159 [(0, 5), (0, 6), (0, 7), (0,
  8)] [(8, 7), (7, 8), (6, 8), (5, 3)] run3_39Hard run3_39Cuts 0 8 = true := by decide +kernel

theorem run3_39Table : hardAll true 67 0 run3_39Hard = true := by decide +kernel

theorem run3_39Codes : codes true 67 0 run3_39Cuts = true := by decide +kernel

def run3_40Hard : List Nat := []

def run3_40Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run3_40Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 5 33 10 11 5 8192 9 3 0 8 1048159 1048535 [(0, 2), (0, 3), (0, 4), (0,
  5)] [(5, 5), (4, 8), (3, 8), (2, 6)] run3_40Hard run3_40Cuts 0 8 = true := by decide +kernel

theorem run3_40Table : hardAll true 67 0 run3_40Hard = true := by decide +kernel

theorem run3_40Codes : codes true 67 0 run3_40Cuts = true := by decide +kernel

def run3_41Hard : List Nat := []

def run3_41Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run3_41Sweep : Plane.slim ⟨100, 646, 264, 143, 10, 20, 786, byParts⟩ 5 2 33 10 11 5 8192 9 3 0 8 1048535 1048576 [(0, 0), (0, 1), (0, 2)] [(2,
  2), (1, 9), (0, 15)] run3_41Hard run3_41Cuts 0 8 = true := by decide +kernel

theorem run3_41Table : hardAll true 67 0 run3_41Hard = true := by decide +kernel

theorem run3_41Codes : codes true 67 0 run3_41Cuts = true := by decide +kernel

def run4_0Hard : List Nat := []

def run4_0Cuts : Marks := [([], []),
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

theorem run4_0Sweep : Plane.slim ⟨100, 612, 246, 134, 10, 19, 752, byParts⟩ 4 2 33 10 9 4 4096 0 4 0 16 1 47 [(0, 0), (0, 1), (0, 2)] [(0, 14), (1,
  8), (2, 4)] run4_0Hard run4_0Cuts 0 16 = true := by decide +kernel

theorem run4_0Table : hardAll true 68 0 run4_0Hard = true := by decide +kernel

theorem run4_0Codes : codes true 68 0 run4_0Cuts = true := by decide +kernel

def run4_1Hard : List Nat := []

def run4_1Cuts : Marks := [([], []),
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

theorem run4_1Sweep : Plane.slim ⟨100, 612, 246, 134, 10, 19, 752, byParts⟩ 4 5 33 10 9 4 4096 0 4 0 16 47 447 [(0, 2), (0, 3), (0, 4), (0, 5)] [(2,
  4), (3, 8), (4, 8), (5, 6)] run4_1Hard run4_1Cuts 0 16 = true := by decide +kernel

theorem run4_1Table : hardAll true 68 0 run4_1Hard = true := by decide +kernel

theorem run4_1Codes : codes true 68 0 run4_1Cuts = true := by decide +kernel

def run4_2Hard : List Nat := []

def run4_2Cuts : Marks := [([], []),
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
  ([(15, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell)], []),
  ([], []),
  ([], [(7340774, 1144094733, 19)]),
  ([], [])]

theorem run4_2Sweep : Plane.slim ⟨100, 612, 246, 134, 10, 19, 752, byParts⟩ 4 8 33 10 9 4 4096 0 4 0 16 447 3839 [(0, 3), (0, 4), (0, 5), (0, 6), (0,
  7), (0, 8)] [(5, 2), (6, 8), (7, 8), (8, 7)] run4_2Hard run4_2Cuts 0 16 = true := by decide +kernel

theorem run4_2Table : hardAll true 68 0 run4_2Hard = true := by decide +kernel

theorem run4_2Codes : codes true 68 0 run4_2Cuts = true := by decide +kernel

def run4_3Hard : List Nat := [532830]

def run4_3Cuts : Marks := [([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], [(3841, 1124812564, 17)]),
  ([], []),
  ([], []),
  ([(8, .cols .cell .cell)], []),
  ([], []),
  ([(1, .cols .cell (.cols .cell .cell))], [(2636697, 1108695443, 2)]),
  ([], [(3153073, 1117054355, 10)]),
  ([], []),
  ([], []),
  ([(1, .cols .cell (.cols .cell .cell))], [(4726368, 1116551825, 9)]),
  ([], [(5259106, 1108210638, 1)]),
  ([], []),
  ([(9, .cols (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))) .cell)], []),
  ([], [(6831071, 1108737005, 2)]),
  ([], [(7350736, 1112626121, 6)]),
  ([], [(7879633, 1108762405, 2)])]

theorem run4_3Sweep : Plane.slim ⟨100, 612, 246, 134, 10, 19, 752, byParts⟩ 4 11 33 10 9 4 4096 0 4 0 16 3839 18431 [(0, 5), (0, 6), (0, 7), (0, 8),
  (0, 9), (0, 10), (0, 11)] [(8, 1), (9, 8), (10, 8), (11, 1)] run4_3Hard run4_3Cuts 0 16 = true := by decide +kernel

theorem run4_3Table : hardAll true 68 0 run4_3Hard = true := by decide +kernel

theorem run4_3Codes : codes true 68 0 run4_3Cuts = true := by decide +kernel

def run4_4Hard : List Nat := [3705514, 4229913, 6851707, 7386801]

def run4_4Cuts : Marks := [([(4, .cols (.cols .cell .cell) .cell)], []),
  ([(12, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], [(2142556, 1097109962, 1)]),
  ([], [(2644291, 1104082562, 9)]),
  ([], []),
  ([], [(3700554, 1101076039, 6)]),
  ([], []),
  ([], [(4745761, 1102245934, 7)]),
  ([(4, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([], [(6322774, 1100950198, 5), (6324955, 1100371606, 4)]),
  ([], [(6856324, 1098934531, 3)]),
  ([], []),
  ([(12, .cols .cell .cell)], [])]

theorem run4_4Sweep : Plane.slim ⟨100, 612, 246, 134, 10, 19, 752, byParts⟩ 4 12 33 10 9 4 4096 0 4 0 16 18431 53247 [(0, 10), (0, 11), (0, 12)] [(11,
  7), (12, 5)] run4_4Hard run4_4Cuts 0 16 = true := by decide +kernel

theorem run4_4Table : hardAll true 68 0 run4_4Hard = true := by decide +kernel

theorem run4_4Codes : codes true 68 0 run4_4Cuts = true := by decide +kernel

def run4_5Hard : List Nat := []

def run4_5Cuts : Marks := [([], []),
  ([], []),
  ([], [(1102402, 1095052797, 9)]),
  ([], [(1630742, 1094365787, 8)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(5857446, 1091095872, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run4_5Sweep : Plane.slim ⟨100, 612, 246, 134, 10, 19, 752, byParts⟩ 4 12 33 10 9 4 4096 0 4 0 16 53247 94207 [(0, 12)] [(12, 10)] run4_5Hard
  run4_5Cuts 0 16 = true := by decide +kernel

theorem run4_5Table : hardAll true 68 0 run4_5Hard = true := by decide +kernel

theorem run4_5Codes : codes true 68 0 run4_5Cuts = true := by decide +kernel

def run4_6Hard : List Nat := []

def run4_6Cuts : Marks := [([], [(103086, 1088919649, 7), (124347, 1086793128, 2)]),
  ([], []),
  ([], [(1155890, 1088677177, 6)]),
  ([], [(1676185, 1089238540, 7)]),
  ([(10, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([], []),
  ([], [(3772714, 1089699509, 7), (3794185, 1087541010, 2)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(6398653, 1089588057, 6)]),
  ([], [(6931148, 1088813209, 4)]),
  ([], []),
  ([], [(7969049, 1090073177, 7)])]

theorem run4_6Sweep : Plane.slim ⟨100, 612, 246, 134, 10, 19, 752, byParts⟩ 4 12 33 10 9 4 4096 0 4 0 16 94207 135167 [(0, 10), (0, 11), (0, 12)]
  [(12, 10)] run4_6Hard run4_6Cuts 0 16 = true := by decide +kernel

theorem run4_6Table : hardAll true 68 0 run4_6Hard = true := by decide +kernel

theorem run4_6Codes : codes true 68 0 run4_6Cuts = true := by decide +kernel

end AsIf.Digamma
