import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 40, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane6_4Cuts : Marks := [([(3, .cols (.cols .cell .cell) .cell), (5, .cols (.cols .cell (.cols .cell .cell)) .cell), (8, .cols .cell .cell), (9, .cols .cell .cell), (12,
  .cols (.cols .cell .cell) .cell), (13, .cols .cell .cell), (16, .cols (.cols (.cols .cell .cell) .cell) .cell), (18, .cols .cell (.cols .cell
  .cell)), (21, .cols .cell .cell)], [(4328020, 1159318740, 11), (4467915, 1124465593, 3)])]

theorem lane6_4Sweep : slices ⟨90, 266, 551, 286, 16, 17, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 11 16 14 919551 3 64 1 14
  16384 [(3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4),
  (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (0, 1)] [] lane6_4Cuts 4 5 = true :=
  by decide +kernel

theorem lane6_4Table : hardAll true 70 (0) [] = true :=
  by decide +kernel

theorem lane6_4Codes0 : codesOn true 70 (0) 0 2 lane6_4Cuts = true :=
  by decide +kernel

theorem lane6_4Codes : codes true 70 (0) lane6_4Cuts = true :=
  codes_all (n := 2) lane6_4Codes0 (by decide +kernel)

def lane6_5Cuts : Marks := [([(2, .cols .cell (.cols (.cols .cell .cell) .cell)), (3, .cols (.cols .cell .cell) .cell), (4, .cols .cell .cell), (5, .cols .cell .cell), (9, .cols
  .cell .cell), (12, .cols .cell .cell), (13, .cols .cell .cell), (15, .cols (.cols .cell .cell) .cell), (16, .cols .cell (.cols .cell .cell)), (21,
  .cols .cell .cell)], [(5508993, 1149811644, 9), (5651410, 1117339917, 1), (5905143, 1135995488, 6)])]

theorem lane6_5Sweep : slices ⟨90, 266, 551, 286, 16, 17, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 10 16 14 919551 3 64 1 14
  16384 [(3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6,
  4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (0, 1)] [] lane6_5Cuts 5 6 = true :=
  by decide +kernel

theorem lane6_5Table : hardAll true 70 (0) [] = true :=
  by decide +kernel

theorem lane6_5Codes0 : codesOn true 70 (0) 0 3 lane6_5Cuts = true :=
  by decide +kernel

theorem lane6_5Codes : codes true 70 (0) lane6_5Cuts = true :=
  codes_all (n := 3) lane6_5Codes0 (by decide +kernel)

def lane6_6Cuts : Marks := [([(2, .cols .cell .cell), (5, .cols .cell .cell), (6, .cols .cell (.cols .cell .cell)), (7, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols
  .cell (.cols .cell .cell)), (10, .cols .cell .cell), (13, .cols (.cols .cell (.cols .cell .cell)) .cell), (14, .cols .cell .cell), (16, .cols (.cols
  .cell .cell) .cell)], [(6294803, 1153440745, 10), (6305747, 1118762270, 2), (7212677, 1151064106, 9), (7221182, 1122808453, 3)])]

theorem lane6_6Sweep : slices ⟨90, 266, 551, 286, 16, 17, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 11 16 14 919551 3 64 1 14
  16384 [(3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4),
  (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (0, 1)] [] lane6_6Cuts 6 7 = true :=
  by decide +kernel

theorem lane6_6Table : hardAll true 70 (0) [] = true :=
  by decide +kernel

theorem lane6_6Codes0 : codesOn true 70 (0) 0 4 lane6_6Cuts = true :=
  by decide +kernel

theorem lane6_6Codes : codes true 70 (0) lane6_6Cuts = true :=
  codes_all (n := 4) lane6_6Codes0 (by decide +kernel)

def lane6_7Cuts : Marks := [([(2, .cols .cell .cell), (4, .cols .cell .cell), (5, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols .cell (.cols .cell .cell)), (12, .cols
  (.cols .cell .cell) .cell), (13, .cols .cell .cell), (14, .cols .cell (.cols .cell .cell)), (28, .cols .cell .cell), (32, .cols .cell (.cols .cell
  .cell))], [(7355935, 1116642927, 1), (7474677, 1151901726, 10), (7476501, 1142179538, 7), (8007662, 1122690852, 3), (8131439, 1143888444, 8)])]

theorem lane6_7Sweep : slices ⟨90, 266, 551, 286, 16, 17, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 14 11 16 14 919551 3 64 1 14
  16384 [(3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4),
  (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (0, 1)] [] lane6_7Cuts 7 8 = true :=
  by decide +kernel

theorem lane6_7Table : hardAll true 70 (0) [] = true :=
  by decide +kernel

theorem lane6_7Codes0 : codesOn true 70 (0) 0 5 lane6_7Cuts = true :=
  by decide +kernel

theorem lane6_7Codes : codes true 70 (0) lane6_7Cuts = true :=
  codes_all (n := 5) lane6_7Codes0 (by decide +kernel)

def lane6_8Cuts : Marks := [([(1, .cols (.cols .cell .cell) .cell), (4, .cols .cell (.cols .cell .cell))], [(160106, 1103101769, 0)]),
  ([(3, .cols .cell .cell), (4, .cols .cell .cell)], [(811065, 1107207852, 1)]),
  ([(3, .cols .cell .cell), (4, .cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell) (.cols .cell .cell))], [(1074518, 1105762595, 1)]),
  ([(4, .cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)) .cell)], [])]

theorem lane6_8Sweep : slices ⟨90, 198, 411, 216, 16, 17, 328, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 11 0) 11 12 16 11 397311 2 64 16384
  14 32768 [(2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12)] [(12, 4)] [1592973] lane6_8Cuts 0 4 = true :=
  by decide +kernel

theorem lane6_8Table : hardAll true 70 (0) [1592973] = true :=
  by decide +kernel

theorem lane6_8Codes0 : codesOn true 70 (0) 0 3 lane6_8Cuts = true :=
  by decide +kernel

theorem lane6_8Codes : codes true 70 (0) lane6_8Cuts = true :=
  codes_all (n := 3) lane6_8Codes0 (by decide +kernel)

def lane6_9Cuts : Marks := [([(2, .cols .cell .cell), (3, .cols .cell .cell), (4, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([(3, .cols .cell (.cols .cell (.cols .cell .cell))), (4, .cols (.cols .cell .cell) .cell)], [(2770565, 1113618790, 3), (2901771, 1113416459, 3),
  (3031597, 1115488399, 3)]),
  ([(2, .cols (.cols .cell .cell) .cell), (3, .cols .cell (.cols .cell (.cols .cell .cell))), (4, .cols .cell .cell)], []),
  ([(1, .cols .cell (.cols .cell .cell)), (3, .cols .cell .cell), (4, .cols .cell .cell)], [(3688306, 1113264131, 3)])]

theorem lane6_9Sweep : slices ⟨90, 198, 411, 216, 16, 17, 328, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 11 0) 11 12 16 11 397311 2 64 16384
  14 32768 [(2, 9), (2, 10), (2, 11), (2, 12)] [(12, 4)] [] lane6_9Cuts 4 8 = true :=
  by decide +kernel

theorem lane6_9Table : hardAll true 70 (0) [] = true :=
  by decide +kernel

theorem lane6_9Codes0 : codesOn true 70 (0) 0 4 lane6_9Cuts = true :=
  by decide +kernel

theorem lane6_9Codes : codes true 70 (0) lane6_9Cuts = true :=
  codes_all (n := 4) lane6_9Codes0 (by decide +kernel)

end AsIf.Trigamma
