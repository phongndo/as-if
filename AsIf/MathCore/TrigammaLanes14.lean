import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 14, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane2_9Cuts : Marks := [([(5, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell)], [(1339812, 1094525754, 14), (1388869, 1095511475, 11), (1451198, 1097187528, 7),
  (1457032, 1097374183, 7), (1572781, 1100765931, 0)]),
  ([(5, .cols .cell (.cols .cell .cell))], [(3414713, 1094189228, 15), (3501657, 1095914968, 10), (3580568, 1098326626, 5), (3618338, 1099401315, 3)]),
  ([(4, .cols .cell .cell), (5, .cols (.cols .cell .cell) .cell)], [(5544303, 1094766826, 13), (5555644, 1094983978, 12), (5604245, 1096074636, 9)]),
  ([(5, .cols .cell (.cols (.cols .cell .cell) .cell))], [(7683680, 1095662692, 11), (7723524, 1096687827, 8)])]

theorem lane2_9Sweep : slices ⟨90, 320, 227, 124, 8, 21, 450, byLoss 142⟩ (poles 90 8) (bulk 90 13 10) (slow 90 16 6) 5 14 8 5 16383 0 4 1310720 18
  1572864 [(0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(14, 16)] [] lane2_9Cuts 0 4 = true :=
  by decide +kernel

theorem lane2_9Table : hardAll true 66 (0) [] = true :=
  by decide +kernel

theorem lane2_9Codes0 : codesOn true 66 (0) 0 14 lane2_9Cuts = true :=
  by decide +kernel

theorem lane2_9Codes : codes true 66 (0) lane2_9Cuts = true :=
  codes_all (n := 14) lane2_9Codes0 (by decide +kernel)

def lane2_10Cuts : Marks := [([(5, .cols .cell .cell), (6, .cols (.cols .cell (.cols .cell .cell)) .cell)], [(1707579, 1107379609, 5)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell))), (5, .cols .cell .cell)], [(3731142, 1103089123, 8), (3825384, 1108255063, 5), (3861944,
  1110210472, 4)])]

theorem lane2_10Sweep : slices ⟨90, 320, 331, 176, 11, 21, 450, byLoss 142⟩ (poles 90 11) (bulk 90 13 10) (slow 90 16 6) 6 15 11 6 32767 0 4 1572864
  18 1835008 [(0, 11), (0, 12), (0, 13), (0, 14), (0, 15)] [(15, 6), (14, 4)] [] lane2_10Cuts 0 2 = true :=
  by decide +kernel

theorem lane2_10Table : hardAll true 66 (0) [] = true :=
  by decide +kernel

theorem lane2_10Codes0 : codesOn true 66 (0) 0 4 lane2_10Cuts = true :=
  by decide +kernel

theorem lane2_10Codes : codes true 66 (0) lane2_10Cuts = true :=
  codes_all (n := 4) lane2_10Codes0 (by decide +kernel)

def lane2_11Cuts : Marks := [([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], [(5887597, 1106443657, 6), (5919995, 1108145994, 5), (6008867, 1114203749, 1)]),
  ([(6, .cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) .cell)], [(7866274, 1100865548, 9), (7956970, 1104711426, 7)])]

theorem lane2_11Sweep : slices ⟨90, 320, 331, 176, 11, 21, 450, byLoss 142⟩ (poles 90 11) (bulk 90 13 10) (slow 90 16 6) 6 15 11 6 32767 0 4 1572864
  18 1835008 [(0, 11), (0, 12), (0, 13), (0, 14), (0, 15)] [(15, 6), (14, 4)] [] lane2_11Cuts 2 4 = true :=
  by decide +kernel

theorem lane2_11Table : hardAll true 66 (0) [] = true :=
  by decide +kernel

theorem lane2_11Codes0 : codesOn true 66 (0) 0 5 lane2_11Cuts = true :=
  by decide +kernel

theorem lane2_11Codes : codes true 66 (0) lane2_11Cuts = true :=
  codes_all (n := 5) lane2_11Codes0 (by decide +kernel)

end AsIf.Trigamma
