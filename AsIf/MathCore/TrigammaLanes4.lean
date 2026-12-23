import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 4, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane0_1Cuts : Marks := [([(5, .cols .cell .cell), (6, .cols .cell .cell), (7, .cols .cell .cell), (9, .cols .cell .cell), (10, .cols .cell (.cols .cell .cell))], [(332558,
  1142930571, 6), (379633, 1140160493, 4), (449679, 1135564584, 2), (460528, 1135033694, 2)])]

theorem lane0_1Sweep : slices ⟨90, 528, 331, 176, 11, 23, 658, byLoss 142⟩ (poles 90 11) (bulk 90 9 10) (slow 90 24 9) 6 15 11 6 32767 0 1 262144 18
  524288 [(0, 12), (0, 13), (0, 14), (0, 15)] [(14, 3), (15, 6), (14, 1)] [317108, 330731] lane0_1Cuts 0 1 = true :=
  by decide +kernel

theorem lane0_1Table : hardAll true 64 (0) [317108, 330731] = true :=
  by decide +kernel

theorem lane0_1Codes0 : codesOn true 64 (0) 0 4 lane0_1Cuts = true :=
  by decide +kernel

theorem lane0_1Codes : codes true 64 (0) lane0_1Cuts = true :=
  codes_all (n := 4) lane0_1Codes0 (by decide +kernel)

def lane0_2Cuts : Marks := [([(9, .cols .cell .cell), (10, .cols .cell (.cols .cell .cell)), (15, .cols .cell .cell)], [(653601, 1126658071, 12), (698520, 1125314812, 10),
  (778700, 1122865727, 8), (883037, 1119486330, 5), (887538, 1119366786, 4)])]

theorem lane0_2Sweep : slices ⟨90, 528, 301, 161, 10, 23, 658, byLoss 142⟩ (poles 90 10) (bulk 90 11 10) (slow 90 24 9) 6 15 10 6 32767 0 1 524288 19
  1048576 [(0, 13), (0, 14), (0, 15)] [(15, 16)] [] lane0_2Cuts 0 1 = true :=
  by decide +kernel

theorem lane0_2Table : hardAll true 64 (0) [] = true :=
  by decide +kernel

theorem lane0_2Codes0 : codesOn true 64 (0) 0 5 lane0_2Cuts = true :=
  by decide +kernel

theorem lane0_2Codes : codes true 64 (0) lane0_2Cuts = true :=
  codes_all (n := 5) lane0_2Codes0 (by decide +kernel)

def lane0_3Cuts : Marks := [([(16, .cols .cell .cell), (22, .cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))], [(1093523, 1115069882, 30), (1121953, 1114299905, 29),
  (1137228, 1113909926, 29), (1229042, 1111865039, 26), (1342096, 1109903064, 23), (1476975, 1108129453, 18), (1676873, 1105209011, 12), (1860873,
  1102782610, 7), (1913450, 1102217480, 5)])]

theorem lane0_3Sweep : slices ⟨90, 528, 241, 131, 8, 23, 658, byLoss 142⟩ (poles 90 8) (bulk 90 13 10) (slow 90 24 9) 6 15 8 6 32767 0 1 1048576 20
  2097152 [(0, 11), (0, 12), (0, 13), (0, 14), (0, 15)] [(15, 32)] [1155002, 1179058, 1241813, 1339735] lane0_3Cuts 0 1 = true :=
  by decide +kernel

theorem lane0_3Table : hardAll true 64 (0) [1155002, 1179058, 1241813, 1339735] = true :=
  by decide +kernel

theorem lane0_3Codes0 : codesOn true 64 (0) 0 9 lane0_3Cuts = true :=
  by decide +kernel

theorem lane0_3Codes : codes true 64 (0) lane0_3Cuts = true :=
  codes_all (n := 9) lane0_3Codes0 (by decide +kernel)

def lane0_4Cuts : Marks := [([(13, .cols (.cols .cell .cell) .cell), (24, .cols (.cols .cell .cell) .cell), (25, .cols .cell (.cols .cell .cell)), (28, .cols .cell .cell)],
  [(2194010, 1099878252, 29), (2205923, 1099799088, 28), (2234233, 1099616334, 27), (2239631, 1099582324, 27), (2316998, 1099122451, 25), (2435415,
  1098108289, 21), (2483772, 1097660862, 20), (2517898, 1097362188, 19), (2573786, 1096901510, 17), (2609890, 1096621558, 16), (2619037, 1096552724,
  16), (2709688, 1095913467, 13), (2726222, 1095804835, 12), (2727813, 1095794505, 12), (2730525, 1095776946, 12), (2730976, 1095774032, 12),
  (2742955, 1095697258, 12), (2746546, 1095674477, 12), (2753843, 1095628510, 11), (2843843, 1095096130, 9), (2864405, 1094983026, 8), (3096617,
  1093897408, 1), (3111428, 1093838937, 1), (3141997, 1093721937, 0)])]

theorem lane0_4Sweep : slices ⟨90, 528, 211, 116, 7, 23, 658, byLoss 142⟩ (poles 90 7) (bulk 90 13 10) (slow 90 24 9) 6 15 7 6 32767 0 1 2097152 20
  3145728 [(0, 13), (0, 14), (0, 15)] [(15, 32)] [2245572] lane0_4Cuts 0 1 = true :=
  by decide +kernel

theorem lane0_4Table : hardAll true 64 (0) [2245572] = true :=
  by decide +kernel

theorem lane0_4Codes0 : codesOn true 64 (0) 0 24 lane0_4Cuts = true :=
  by decide +kernel

theorem lane0_4Codes : codes true 64 (0) lane0_4Cuts = true :=
  codes_all (n := 24) lane0_4Codes0 (by decide +kernel)

end AsIf.Trigamma
