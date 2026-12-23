import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 88, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane12_0Cuts : Marks := [([(2, .cols .cell .cell), (4, .cols .cell (.cols .cell .cell)), (8, .cols .cell .cell), (9, .cols .cell .cell), (10, .cols .cell .cell), (12, .cols
  .cell (.cols .cell .cell)), (17, .cols .cell (.cols .cell .cell))], [(57381, 1161801990, 12)]),
  ([(4, .cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))), (5, .cols .cell (.cols .cell .cell)), (8, .cols .cell .cell), (9, .cols .cell
  .cell), (17, .cols .cell .cell)], [(694288, 1182795413, 16)]),
  ([(2, .cols .cell .cell), (5, .cols .cell (.cols .cell .cell)), (6, .cols .cell .cell), (8, .cols (.cols (.cols .cell .cell) .cell) .cell), (9, .cols
  .cell .cell), (11, .cols .cell .cell), (16, .cols .cell .cell), (17, .cols (.cols .cell .cell) .cell)], []),
  ([(4, .cols .cell (.cols .cell .cell)), (6, .cols (.cols .cell (.cols .cell .cell)) .cell), (8, .cols .cell .cell), (9, .cols .cell .cell), (13, .cols
  .cell .cell)], [(1587301, 1137654873, 6)])]

theorem lane12_0Sweep : slices ⟨90, 198, 411, 216, 16, 11, 328, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 11 0) 11 5 16 11 522271 8 4096 1 8
  256 [(8, 0), (8, 1), (8, 2), (8, 3), (8, 4), (8, 5)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (0, 1)] [] lane12_0Cuts 0 4 = true :=
  by decide +kernel

theorem lane12_0Table : hardAll true 76 (0) [] = true :=
  by decide +kernel

theorem lane12_0Codes0 : codesOn true 76 (0) 0 3 lane12_0Cuts = true :=
  by decide +kernel

theorem lane12_0Codes : codes true 76 (0) lane12_0Cuts = true :=
  codes_all (n := 3) lane12_0Codes0 (by decide +kernel)

def lane12_1Cuts : Marks := [([(2, .cols .cell .cell), (3, .cols (.cols .cell .cell) .cell), (4, .cols .cell .cell), (5, .cols (.cols (.cols (.cols .cell (.cols .cell .cell))
  .cell) .cell) .cell), (8, .cols .cell .cell), (9, .cols .cell .cell)], [(2136084, 1176757299, 15), (2187477, 1119854238, 2), (2297902, 1157115726,
  11), (2500724, 1134395907, 5)]),
  ([(3, .cols .cell .cell), (5, .cols .cell .cell), (15, .cols .cell .cell)], [(2859104, 1139094818, 6), (2965586, 1142736178, 7)]),
  ([(3, .cols .cell .cell), (4, .cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell .cell))), (9, .cols .cell (.cols .cell .cell)), (12,
  .cols .cell .cell)], []),
  ([(4, .cols .cell .cell), (5, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols (.cols (.cols .cell .cell) .cell) .cell), (10, .cols .cell .cell),
  (13, .cols (.cols .cell .cell) .cell)], [(3842148, 1137925673, 6), (4145232, 1143253560, 7)])]

theorem lane12_1Sweep : slices ⟨90, 198, 411, 216, 16, 11, 328, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 11 0) 11 5 16 11 522271 8 4096 1 8
  256 [(8, 0), (8, 1), (8, 2), (8, 3), (8, 4), (8, 5)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (0, 1)] [] lane12_1Cuts 4 8 = true :=
  by decide +kernel

theorem lane12_1Table : hardAll true 76 (0) [] = true :=
  by decide +kernel

theorem lane12_1Codes0 : codesOn true 76 (0) 0 8 lane12_1Cuts = true :=
  by decide +kernel

theorem lane12_1Codes : codes true 76 (0) lane12_1Cuts = true :=
  codes_all (n := 8) lane12_1Codes0 (by decide +kernel)

def lane12_2Cuts : Marks := [([(3, .cols .cell .cell), (5, .cols (.cols .cell (.cols .cell .cell)) .cell), (6, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols .cell
  .cell)], []),
  ([(2, .cols .cell .cell), (5, .cols .cell .cell), (7, .cols (.cols .cell .cell) .cell), (11, .cols .cell (.cols .cell .cell))], [(4855881, 1145411494,
  8)]),
  ([(2, .cols .cell .cell), (6, .cols .cell .cell), (9, .cols .cell .cell), (11, .cols .cell .cell), (12, .cols .cell .cell)], [(5765170, 1154621565,
  10)]),
  ([(3, .cols .cell .cell), (4, .cols .cell (.cols .cell .cell)), (5, .cols .cell .cell), (7, .cols (.cols .cell .cell) .cell), (8, .cols .cell .cell),
  (9, .cols .cell (.cols .cell .cell)), (10, .cols .cell .cell), (11, .cols .cell .cell)], [(6088739, 1163277162, 12)])]

theorem lane12_2Sweep : slices ⟨90, 198, 411, 216, 16, 11, 328, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 11 0) 11 5 16 11 522271 8 4096 1 8
  256 [(8, 0), (8, 1), (8, 2), (8, 3), (8, 4), (8, 5)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (0, 1)] [] lane12_2Cuts 8 12 = true :=
  by decide +kernel

theorem lane12_2Table : hardAll true 76 (0) [] = true :=
  by decide +kernel

theorem lane12_2Codes0 : codesOn true 76 (0) 0 3 lane12_2Cuts = true :=
  by decide +kernel

theorem lane12_2Codes : codes true 76 (0) lane12_2Cuts = true :=
  codes_all (n := 3) lane12_2Codes0 (by decide +kernel)

end AsIf.Trigamma
