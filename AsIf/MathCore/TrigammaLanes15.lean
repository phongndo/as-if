import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 15, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane2_12Cuts : Marks := [([(52, .cols .cell .cell), (55, .cols .cell .cell), (56, .cols .cell .cell), (57, .cols (.cols .cell .cell) (.cols .cell .cell)), (58, .cols .cell
  .cell), (59, .cols .cell .cell), (60, .cols .cell .cell), (61, .cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell))), (62, .cols (.cols .cell
  (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell)), (63, .cols .cell .cell), (65, .cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols
  .cell (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell)))))), (67, .cols .cell .cell), (68, .cols (.cols .cell .cell) .cell)],
  [(1884461, 1120455149, 66), (1902841, 1122978449, 65), (2000612, 1139638786, 61), (2009129, 1141813272, 61), (2045129, 1154188660, 58), (2055766,
  1159769545, 57), (2057771, 1160867759, 56), (2068021, 1168248270, 55)])]

theorem lane2_12Sweep : slices ⟨90, 320, 481, 251, 16, 21, 450, byLoss 142⟩ (poles 90 16) (bulk 90 14 10) (slow 90 16 6) 6 15 16 6 32767 0 4 1835008
  18 2097152 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (0, 15)]
  [(15, 4), (14, 4), (13, 4), (12, 4), (11, 4), (10, 4), (9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] []
  lane2_12Cuts 0 1 = true :=
  by decide +kernel

theorem lane2_12Table : hardAll true 66 (0) [] = true :=
  by decide +kernel

theorem lane2_12Codes0 : codesOn true 66 (0) 0 8 lane2_12Cuts = true :=
  by decide +kernel

theorem lane2_12Codes : codes true 66 (0) lane2_12Cuts = true :=
  codes_all (n := 8) lane2_12Codes0 (by decide +kernel)

def lane2_13Cuts : Marks := [([(40, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell), (46, .cols .cell (.cols .cell .cell)), (48, .cols .cell (.cols .cell .cell)),
  (58, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols .cell .cell)), (60, .cols .cell (.cols .cell .cell)), (61, .cols .cell (.cols
  .cell (.cols .cell .cell))), (62, .cols .cell (.cols (.cols .cell .cell) .cell)), (63, .cols .cell .cell), (68, .cols (.cols .cell .cell) .cell)],
  [(4043181, 1128513081, 64), (4055863, 1130930871, 64), (4156085, 1161584934, 56)])]

theorem lane2_13Sweep : slices ⟨90, 320, 481, 251, 16, 21, 450, byLoss 142⟩ (poles 90 16) (bulk 90 14 10) (slow 90 16 6) 6 15 16 6 32767 0 4 1835008
  18 2097152 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (0, 15)]
  [(15, 4), (14, 4), (13, 4), (12, 4), (11, 4), (10, 4), (9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] []
  lane2_13Cuts 1 2 = true :=
  by decide +kernel

theorem lane2_13Table : hardAll true 66 (0) [] = true :=
  by decide +kernel

theorem lane2_13Codes0 : codesOn true 66 (0) 0 3 lane2_13Cuts = true :=
  by decide +kernel

theorem lane2_13Codes : codes true 66 (0) lane2_13Cuts = true :=
  codes_all (n := 3) lane2_13Codes0 (by decide +kernel)

def lane2_14Cuts : Marks := [([(41, .cols .cell .cell), (50, .cols .cell .cell), (54, .cols .cell .cell), (58, .cols .cell (.cols (.cols .cell .cell) .cell)), (59, .cols .cell
  .cell), (60, .cols (.cols .cell (.cols .cell .cell)) .cell), (61, .cols .cell (.cols .cell (.cols .cell .cell))), (62, .cols (.cols .cell (.cols
  .cell (.cols .cell .cell))) .cell), (63, .cols .cell .cell), (65, .cols .cell .cell), (66, .cols (.cols .cell (.cols (.cols (.cols .cell (.cols
  .cell .cell)) .cell) .cell)) (.cols (.cols .cell .cell) .cell))], [(6069881, 1119461063, 66), (6100755, 1123568192, 65), (6102619, 1123882533, 65),
  (6260919, 1167293480, 55), (6272565, 1178639470, 52)])]

theorem lane2_14Sweep : slices ⟨90, 320, 481, 251, 16, 21, 450, byLoss 142⟩ (poles 90 16) (bulk 90 14 10) (slow 90 16 6) 6 15 16 6 32767 0 4 1835008
  18 2097152 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (0, 15)]
  [(15, 4), (14, 4), (13, 4), (12, 4), (11, 4), (10, 4), (9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] []
  lane2_14Cuts 2 3 = true :=
  by decide +kernel

theorem lane2_14Table : hardAll true 66 (0) [] = true :=
  by decide +kernel

theorem lane2_14Codes0 : codesOn true 66 (0) 0 5 lane2_14Cuts = true :=
  by decide +kernel

theorem lane2_14Codes : codes true 66 (0) lane2_14Cuts = true :=
  codes_all (n := 5) lane2_14Codes0 (by decide +kernel)

end AsIf.Trigamma
