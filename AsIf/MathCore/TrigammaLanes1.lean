import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 1, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def laneH_0Cuts : Marks := [([(1, .cell), (2, .cell), (3, .cell), (4, .cell), (5, .cell), (6, .cell), (7, .cell), (8, .cell), (9, .cell), (10, .cell), (11, .cell), (12, .cell),
  (13, .cell), (14, .cell), (15, .cell), (16, .cell), (17, .cell), (18, .cell), (19, .cell), (20, .cell), (21, .cell), (22, .cell), (23, .cell), (24,
  .cell), (25, .cell), (26, .cell), (27, .cell), (28, .cell), (29, .cell), (30, .cell), (31, .cell), (32, .cell)], [(8426225, 1091501709, 30),
  (8468675, 1091505709, 29), (8551312, 1091517222, 27), (8684699, 1091546240, 22), (8729779, 1091558976, 21), (8958996, 1091646930, 14), (9011405,
  1091672562, 12), (9027806, 1091681012, 12), (9210944, 1091789465, 6), (9331000, 1091874922, 3), (9372616, 1091907270, 1)])]

theorem laneH_0Sweep : slices ⟨90, 805, 211, 116, 7, 24, 935, byLoss 142⟩ (poles 90 7) (bulk 90 10 10) (slow 90 35 10) 7 15 7 7 32767 0 0 8388608 20
  9437184 [(0, 15)] [(15, 32)] [] laneH_0Cuts 0 1 = true :=
  by decide +kernel

theorem laneH_0Table : hardAll true 63 (8388608) [] = true :=
  by decide +kernel

theorem laneH_0Codes0 : codesOn true 63 (8388608) 0 11 laneH_0Cuts = true :=
  by decide +kernel

theorem laneH_0Codes : codes true 63 (8388608) laneH_0Cuts = true :=
  codes_all (n := 11) laneH_0Codes0 (by decide +kernel)

def laneH_1Cuts : Marks := [([(1, .cell), (2, .cell), (3, .cell), (4, .cell), (5, .cols .cell (.cols .cell .cell)), (6, .cell), (7, .cell), (8, .cell), (9, .cell), (10, .cell),
  (11, .cell), (12, .cell), (13, .cell), (14, .cell), (15, .cell), (16, .cell), (17, .cell), (18, .cell), (19, .cell), (20, .cell), (21, .cell), (22,
  .cell), (23, .cell), (24, .cell), (25, .cell), (26, .cell), (27, .cell), (28, .cell), (29, .cell), (30, .cell), (31, .cell), (32, .cell)],
  [(9478578, 1091996123, 30), (9559487, 1092070377, 28), (9647850, 1092157992, 25), (9755228, 1092273900, 22), (9789202, 1092312789, 21), (9799907,
  1092325267, 20), (9945141, 1092505448, 16), (9968095, 1092535827, 15), (10025536, 1092614188, 14), (10108435, 1092733319, 11), (10156751,
  1092806134, 10), (10173456, 1092831900, 9), (10239767, 1092937244, 7), (10289315, 1093019213, 5), (10320175, 1093071707, 5), (10341024, 1093107809,
  4), (10341501, 1093108641, 4), (10352456, 1093127823, 4), (10361419, 1093143625, 3), (10380277, 1093177190, 3)])]

theorem laneH_1Sweep : slices ⟨90, 805, 211, 116, 7, 24, 935, byLoss 142⟩ (poles 90 7) (bulk 90 10 10) (slow 90 35 10) 7 15 7 7 32767 0 0 9437184 20
  10485760 [(0, 13), (0, 14), (0, 15)] [(15, 32)] [] laneH_1Cuts 0 1 = true :=
  by decide +kernel

theorem laneH_1Table : hardAll true 63 (8388608) [] = true :=
  by decide +kernel

theorem laneH_1Codes0 : codesOn true 63 (8388608) 0 20 laneH_1Cuts = true :=
  by decide +kernel

theorem laneH_1Codes : codes true 63 (8388608) laneH_1Cuts = true :=
  codes_all (n := 20) laneH_1Codes0 (by decide +kernel)

def laneH_2Cuts : Marks := [([(1, .cell), (2, .cell), (3, .cell), (4, .cell), (5, .cell), (6, .cell), (7, .cell), (8, .cell), (9, .cell), (10, .cell), (11, .cell), (12, .cell),
  (13, .cell), (14, .cell), (15, .cell), (16, .cell), (17, .cell), (18, .cols (.cols (.cols .cell .cell) .cell) .cell), (19, .cell), (20, .cell), (21,
  .cell), (22, .cell), (23, .cell), (24, .cell), (25, .cell), (26, .cell), (27, .cell), (28, .cell), (29, .cell), (30, .cell), (31, .cell), (32,
  .cell)], [(10506343, 1093412888, 31), (10537850, 1093474964, 30), (10538547, 1093476353, 30), (10576364, 1093552628, 29), (10608316, 1093618574,
  28), (10611758, 1093625761, 28), (10791682, 1094024843, 22), (10814768, 1094079502, 21), (10943717, 1094400209, 18), (10946303, 1094406916, 17),
  (10947009, 1094408748, 17), (10952058, 1094421881, 17), (11088563, 1094793512, 13), (11104742, 1094839748, 13), (11150955, 1094974473, 11),
  (11187574, 1095084091, 10), (11328076, 1095529318, 6), (11367888, 1095662934, 5), (11392527, 1095747355, 4), (11393495, 1095750698, 4), (11432896,
  1095888594, 3), (11459454, 1095983534, 2), (11489412, 1096092601, 1)])]

theorem laneH_2Sweep : slices ⟨90, 805, 211, 116, 7, 24, 935, byLoss 142⟩ (poles 90 7) (bulk 90 10 10) (slow 90 35 10) 7 15 7 7 32767 0 0 10485760 20
  11534336 [(0, 12), (0, 13), (0, 14), (0, 15)] [(15, 32)] [] laneH_2Cuts 0 1 = true :=
  by decide +kernel

theorem laneH_2Table : hardAll true 63 (8388608) [] = true :=
  by decide +kernel

theorem laneH_2Codes0 : codesOn true 63 (8388608) 0 23 laneH_2Cuts = true :=
  by decide +kernel

theorem laneH_2Codes : codes true 63 (8388608) laneH_2Cuts = true :=
  codes_all (n := 23) laneH_2Codes0 (by decide +kernel)

def laneH_3Cuts : Marks := [([(1, .cell), (2, .cell), (3, .cell), (4, .cell), (6, .cell), (7, .cell), (9, .cell), (10, .cell), (11, .cell), (12, .cell), (13, .cell), (14, .cols
  .cell .cell), (15, .cols .cell .cell), (16, .cell), (17, .cell), (18, .cell), (19, .cell), (20, .cell), (21, .cell), (22, .cell), (23, .cell), (24,
  .cell), (25, .cell), (26, .cell), (27, .cell), (28, .cell), (29, .cell), (30, .cell), (31, .cell), (32, .cell)], [(11637882, 1096665500, 28),
  (11639012, 1096670076, 28), (11666454, 1096782249, 27), (11682950, 1096850653, 27), (11743207, 1097106916, 25), (11890997, 1097780421, 21),
  (11907134, 1097858058, 20), (11943477, 1098036019, 19), (11970904, 1098173236, 18), (11987120, 1098255570, 18), (11997777, 1098310172, 17),
  (12062295, 1098649326, 15), (12078588, 1098737364, 15), (12092098, 1098811113, 14), (12238522, 1099281933, 10), (12247495, 1099309257, 10),
  (12444436, 1099954991, 4), (12500559, 1100156425, 2), (12503049, 1100165554, 2), (12532684, 1100275509, 1)])]

theorem laneH_3Sweep : slices ⟨90, 805, 211, 116, 7, 24, 935, byLoss 142⟩ (poles 90 7) (bulk 90 11 10) (slow 90 35 10) 7 15 7 7 32767 0 0 11534336 20
  12582912 [(0, 14), (0, 15)] [(15, 32)] [] laneH_3Cuts 0 1 = true :=
  by decide +kernel

theorem laneH_3Table : hardAll true 63 (8388608) [] = true :=
  by decide +kernel

theorem laneH_3Codes0 : codesOn true 63 (8388608) 0 20 laneH_3Cuts = true :=
  by decide +kernel

theorem laneH_3Codes : codes true 63 (8388608) laneH_3Cuts = true :=
  codes_all (n := 20) laneH_3Codes0 (by decide +kernel)

end AsIf.Trigamma
