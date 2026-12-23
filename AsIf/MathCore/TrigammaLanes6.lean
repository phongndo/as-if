import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 6, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane0_8Cuts : Marks := [([(1, .cols .cell (.cols .cell .cell)), (2, .cols .cell .cell), (16, .cols .cell (.cols .cell .cell))], [(6346533, 1101084477, 30), (6365875,
  1101250114, 29), (6588223, 1103568835, 22), (6625102, 1104042933, 21), (6669875, 1104660898, 20), (6674699, 1104730439, 20), (6765283, 1106155654,
  17), (7023205, 1109601160, 9)])]

theorem lane0_8Sweep : slices ⟨90, 528, 241, 131, 8, 23, 658, byLoss 142⟩ (poles 90 8) (bulk 90 13 10) (slow 90 24 9) 6 15 8 6 32767 0 1 6291456 20
  7340032 [(0, 13), (0, 14), (0, 15)] [(15, 32)] [] lane0_8Cuts 0 1 = true :=
  by decide +kernel

theorem lane0_8Table : hardAll true 64 (0) [] = true :=
  by decide +kernel

theorem lane0_8Codes0 : codesOn true 64 (0) 0 8 lane0_8Cuts = true :=
  by decide +kernel

theorem lane0_8Codes : codes true 64 (0) lane0_8Cuts = true :=
  codes_all (n := 8) lane0_8Codes0 (by decide +kernel)

def lane0_9Cuts : Marks := [([(1, .cols .cell .cell), (16, .cols .cell .cell)], [(7657607, 1124507204, 6), (7704183, 1125721423, 4), (7755627, 1127386327, 3)])]

theorem lane0_9Sweep : slices ⟨90, 528, 301, 161, 10, 23, 658, byLoss 142⟩ (poles 90 10) (bulk 90 11 10) (slow 90 24 9) 6 15 10 6 32767 0 1 7340032 19
  7864320 [(0, 14), (0, 15)] [(15, 16)] [7594990] lane0_9Cuts 0 1 = true :=
  by decide +kernel

theorem lane0_9Table : hardAll true 64 (0) [7594990] = true :=
  by decide +kernel

theorem lane0_9Codes0 : codesOn true 64 (0) 0 3 lane0_9Cuts = true :=
  by decide +kernel

theorem lane0_9Codes : codes true 64 (0) lane0_9Cuts = true :=
  codes_all (n := 3) lane0_9Codes0 (by decide +kernel)

def lane0_10Cuts : Marks := [([(9, .cols .cell .cell), (10, .cols .cell .cell)], [(7909317, 1134206366, 8), (8051031, 1142626634, 4), (8084471, 1144973666, 2), (8111475,
  1147521013, 0), (8118737, 1148339772, 0)])]

theorem lane0_10Sweep : slices ⟨90, 528, 331, 176, 11, 23, 658, byLoss 142⟩ (poles 90 11) (bulk 90 9 10) (slow 90 24 9) 6 15 11 6 32767 0 1 7864320 18
  8126464 [(0, 14), (0, 15)] [(15, 6), (14, 4)] [] lane0_10Cuts 0 1 = true :=
  by decide +kernel

theorem lane0_10Table : hardAll true 64 (0) [] = true :=
  by decide +kernel

theorem lane0_10Codes0 : codesOn true 64 (0) 0 5 lane0_10Cuts = true :=
  by decide +kernel

theorem lane0_10Codes : codes true 64 (0) lane0_10Cuts = true :=
  codes_all (n := 5) lane0_10Codes0 (by decide +kernel)

def lane0_11Cuts : Marks := [([(42, .cols .cell (.cols (.cols .cell .cell) .cell)), (50, .cols .cell (.cols .cell .cell)), (51, .cols .cell .cell), (56, .cols (.cols (.cols .cell
  (.cols .cell .cell)) .cell) .cell), (58, .cols (.cols .cell .cell) (.cols .cell .cell)), (59, .cols .cell .cell), (61, .cols (.cols .cell .cell)
  (.cols .cell .cell)), (63, .cols .cell .cell), (65, .cols (.cols .cell .cell) .cell), (66, .cols (.cols .cell .cell) .cell), (67, .cols .cell
  .cell), (68, .cols .cell (.cols .cell .cell))], [(8156070, 1151535014, 67), (8203265, 1157641643, 65), (8238546, 1162050806, 64), (8304664,
  1176245349, 61), (8307129, 1176873439, 60), (8332952, 1186037836, 58), (8334497, 1186711518, 58), (8339699, 1189468240, 57), (8339947, 1189622154,
  57), (8344170, 1191916903, 57), (8370768, 1213721573, 52)])]

theorem lane0_11Sweep : slices ⟨90, 528, 481, 251, 16, 23, 658, byLoss 142⟩ (poles 90 16) (bulk 90 9 10) (slow 90 24 9) 6 14 16 6 32767 0 1 8126464 18
  8388608 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(15, 4), (14,
  4), (13, 4), (12, 4), (11, 4), (10, 4), (9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane0_11Cuts 0 1 = true :=
  by decide +kernel

theorem lane0_11Table : hardAll true 64 (0) [] = true :=
  by decide +kernel

theorem lane0_11Codes0 : codesOn true 64 (0) 0 11 lane0_11Cuts = true :=
  by decide +kernel

theorem lane0_11Codes : codes true 64 (0) lane0_11Cuts = true :=
  codes_all (n := 11) lane0_11Codes0 (by decide +kernel)

end AsIf.Trigamma
