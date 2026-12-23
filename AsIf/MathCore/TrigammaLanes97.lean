import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 97, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane13_2Cuts : Marks := [([(2, .cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols .cell .cell))), (4, .cols .cell (.cols .cell .cell)), (5, .cols .cell .cell), (8,
  .cols .cell (.cols .cell .cell)), (9, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(4679778, 1122045960, 2), (5206101, 1125414775, 3),
  (5220387, 1146540488, 8)]),
  ([(2, .cols .cell .cell), (3, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols .cell .cell), (10, .cols .cell .cell), (13, .cols (.cols .cell
  .cell) .cell)], [(5842963, 1161150196, 11), (5843987, 1161150197, 11), (6123588, 1130763832, 4)])]

theorem lane13_2Sweep : slices ⟨90, 266, 511, 266, 16, 10, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 13 4 16 13 1047567 10 8192 1
  7 128 [(10, 0), (10, 1), (10, 2), (10, 3), (10, 4)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (0, 1)] [] lane13_2Cuts 4 6 = true :=
  by decide +kernel

theorem lane13_2Table : hardAll true 77 (0) [] = true :=
  by decide +kernel

theorem lane13_2Codes0 : codesOn true 77 (0) 0 6 lane13_2Cuts = true :=
  by decide +kernel

theorem lane13_2Codes : codes true 77 (0) lane13_2Cuts = true :=
  codes_all (n := 6) lane13_2Codes0 (by decide +kernel)

def lane13_3Cuts : Marks := [([(2, .cols .cell .cell), (5, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols .cell .cell)], [(6332439, 1157115726, 10), (6333463, 1157115727,
  10), (6606912, 1132570717, 4), (6701181, 1116536536, 1), (6772848, 1118694382, 1), (6973500, 1133726379, 5)]),
  ([(4, .cols .cell .cell), (5, .cols .cell (.cols .cell .cell)), (8, .cols .cell .cell), (9, .cols .cell .cell), (14, .cols (.rows .cell (.rows (.rows
  (.rows .cell (.rows (.rows .cell (.rows .cell (.rows (.rows .cell .cell) .cell))) .cell)) .cell) .cell)) .cell)], [(7954445, 1170341647, 13),
  (7955469, 1170341647, 13), (7956493, 1170341648, 13), (7957517, 1170341648, 13), (8268843, 1141807607, 7)])]

theorem lane13_3Sweep : slices ⟨90, 266, 511, 266, 16, 10, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 13 4 16 13 1047567 10 8192 1
  7 128 [(1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (10, 1), (10, 2), (10, 3), (10, 4)] [(0, 6), (1, 4), (2, 4),
  (3, 4), (4, 4), (0, 1)] [] lane13_3Cuts 6 8 = true :=
  by decide +kernel

theorem lane13_3Table : hardAll true 77 (0) [] = true :=
  by decide +kernel

theorem lane13_3Codes0 : codesOn true 77 (0) 0 11 lane13_3Cuts = true :=
  by decide +kernel

theorem lane13_3Codes : codes true 77 (0) lane13_3Cuts = true :=
  codes_all (n := 11) lane13_3Codes0 (by decide +kernel)

def lane13_4Cuts : Marks := [([(3, .cols .cell .cell), (4, .cols .cell .cell)], [(36027, 1107690532, 2)]),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell), (3, .cols .cell (.cols .cell .cell)), (4, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([], []),
  ([(3, .cols .cell .cell), (4, .cols .cell (.cols .cell .cell))], []),
  ([(4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], [(1642668, 1109111717, 2), (1657034, 1105857935, 1)]),
  ([(3, .cols .cell .cell), (4, .cols (.cols .cell (.cols .cell .cell)) .cell)], []),
  ([(3, .cols .cell (.cols .cell .cell))], []),
  ([(3, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([(3, .cols .cell .cell)], []),
  ([], [(3573974, 1104407807, 1)]),
  ([(3, .cols .cell .cell), (4, .cols (.cols (.cols .cell .cell) (.cols .cell .cell)) .cell)], [(3867852, 1105598051, 1)]),
  ([(4, .cols .cell .cell)], [(4011241, 1102561971, 0)])]

theorem lane13_4Sweep : slices ⟨90, 153, 283, 152, 16, 10, 283, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 9 0) 8 5 16 8 261151 8 8192 128 7
  256 [(8, 1), (8, 2), (8, 3), (8, 4), (8, 5)] [(5, 4)] [] lane13_4Cuts 0 16 = true :=
  by decide +kernel

theorem lane13_4Table : hardAll true 77 (0) [] = true :=
  by decide +kernel

theorem lane13_4Codes0 : codesOn true 77 (0) 0 6 lane13_4Cuts = true :=
  by decide +kernel

theorem lane13_4Codes : codes true 77 (0) lane13_4Cuts = true :=
  codes_all (n := 6) lane13_4Codes0 (by decide +kernel)

end AsIf.Trigamma
