import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 7, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane1_0Cuts : Marks := [([(2, .cols .cell (.cols .cell .cell)), (4, .cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell))), (5, .cols (.cols (.cols (.cols .cell (.cols
  .cell .cell)) .cell) .cell) (.cols .cell .cell)), (6, .cols .cell (.cols .cell .cell)), (7, .cols (.cols .cell .cell) .cell), (9, .cols (.cols .cell
  (.cols (.cols .cell .cell) .cell)) .cell), (13, .cols (.cols .cell (.cols .cell .cell)) .cell), (16, .cols (.cols .cell .cell) .cell), (17, .cols
  .cell .cell), (20, .cols (.cols .cell .cell) .cell), (21, .cols .cell .cell), (23, .cols .cell .cell), (25, .cols .cell .cell), (37, .cols .cell
  .cell)], [(8573, 1214890261, 20), (72804, 1162845862, 8), (96207, 1156444739, 7), (100458, 1155154875, 6), (102633, 1154556029, 6), (114032,
  1151957450, 6), (142204, 1146763041, 4)])]

theorem lane1_0Sweep : slices ⟨90, 420, 481, 251, 16, 22, 550, byLoss 142⟩ (poles 90 16) (bulk 90 11 10) (slow 90 20 8) 6 15 16 6 32767 0 2 1 18
  262144 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (0, 15)] [(0,
  6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (12, 4), (13, 4), (14, 4), (15, 4), (0, 1)] []
  lane1_0Cuts 0 1 = true :=
  by decide +kernel

theorem lane1_0Table : hardAll true 65 (0) [] = true :=
  by decide +kernel

theorem lane1_0Codes0 : codesOn true 65 (0) 0 7 lane1_0Cuts = true :=
  by decide +kernel

theorem lane1_0Codes : codes true 65 (0) lane1_0Cuts = true :=
  codes_all (n := 7) lane1_0Codes0 (by decide +kernel)

def lane1_1Cuts : Marks := [([(3, .cols .cell (.cols .cell (.cols .cell .cell))), (4, .cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell)), (5, .cols (.cols .cell (.cols
  .cell .cell)) .cell), (6, .cols .cell (.cols .cell (.cols .cell .cell))), (7, .cols (.cols .cell .cell) .cell), (8, .cols .cell (.cols (.cols .cell
  .cell) .cell)), (9, .cols (.cols (.cols (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell) .cell) .cell) .cell) .cell), (10, .cols
  .cell .cell), (11, .cols .cell .cell), (13, .cols .cell .cell), (15, .cols .cell .cell), (17, .cols .cell (.cols .cell .cell)), (18, .cols .cell
  .cell), (21, .cols .cell .cell), (25, .cols .cell .cell)], [(4197964, 1235243040, 25), (4199548, 1226583834, 23), (4205991, 1207669039, 19),
  (4212373, 1196588539, 16), (4225101, 1183903364, 13), (4237194, 1175812410, 11), (4264120, 1164034868, 8), (4295460, 1154959375, 6), (4302803,
  1153117532, 6), (4332665, 1147567585, 4), (4432607, 1134323855, 1)])]

theorem lane1_1Sweep : slices ⟨90, 420, 481, 251, 16, 22, 550, byLoss 142⟩ (poles 90 16) (bulk 90 11 10) (slow 90 20 8) 6 15 16 6 32767 0 2 1 18
  262144 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (0, 15)] [(0,
  6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (12, 4), (13, 4), (14, 4), (15, 4), (0, 1)] []
  lane1_1Cuts 1 2 = true :=
  by decide +kernel

theorem lane1_1Table : hardAll true 65 (0) [] = true :=
  by decide +kernel

theorem lane1_1Codes0 : codesOn true 65 (0) 0 11 lane1_1Cuts = true :=
  by decide +kernel

theorem lane1_1Codes : codes true 65 (0) lane1_1Cuts = true :=
  codes_all (n := 11) lane1_1Codes0 (by decide +kernel)

def lane1_2Cuts : Marks := [([(6, .cols .cell (.cols .cell (.cols .cell .cell))), (9, .cols .cell .cell)], [(332678, 1126295282, 6), (376502, 1123950938, 5), (453570,
  1118896272, 2), (487482, 1117392840, 1)]),
  ([(4, .cols .cell .cell), (5, .cols .cell .cell), (6, .cols .cell .cell), (10, .cols .cell .cell)], [(4470162, 1131034616, 9), (4482210, 1129793318,
  8), (4609901, 1121049875, 3)])]

theorem lane1_2Sweep : slices ⟨90, 420, 331, 176, 11, 22, 550, byLoss 142⟩ (poles 90 11) (bulk 90 11 10) (slow 90 20 8) 6 15 11 6 32767 0 2 262144 18
  524288 [(0, 12), (0, 13), (0, 14), (0, 15)] [(14, 3), (15, 6), (14, 1)] [] lane1_2Cuts 0 2 = true :=
  by decide +kernel

theorem lane1_2Table : hardAll true 65 (0) [] = true :=
  by decide +kernel

theorem lane1_2Codes0 : codesOn true 65 (0) 0 7 lane1_2Cuts = true :=
  by decide +kernel

theorem lane1_2Codes : codes true 65 (0) lane1_2Cuts = true :=
  codes_all (n := 7) lane1_2Codes0 (by decide +kernel)

end AsIf.Trigamma
