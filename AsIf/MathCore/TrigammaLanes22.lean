import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 22, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane3_15Cuts : Marks := [([(42, .cols .cell (.cols .cell .cell)), (50, .cols .cell .cell), (54, .cols .cell .cell), (55, .cols .cell .cell), (57, .cols .cell .cell), (62,
  .cols (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)) .cell), (64, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(3056128,
  1124873480, 61), (3083000, 1133335623, 59), (3143415, 1212724261, 40)]),
  ([(45, .cols .cell .cell), (51, .cols .cell .cell), (53, .cols .cell .cell), (57, .cols .cell .cell), (58, .cols .cell (.cols (.cols .cell .cell)
  .cell)), (61, .cols .cell .cell), (62, .cols .cell (.cols .cell .cell)), (63, .cols .cell .cell)], [(4072559, 1117451770, 63)])]

theorem lane3_15Sweep : slices ⟨90, 247, 451, 236, 16, 20, 377, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 13 2) 5 14 16 5 16383 0 8 917504 17
  1048576 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(14, 4), (13,
  4), (12, 4), (11, 4), (10, 4), (9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane3_15Cuts 2 4 = true :=
  by decide +kernel

theorem lane3_15Table : hardAll true 67 (0) [] = true :=
  by decide +kernel

theorem lane3_15Codes0 : codesOn true 67 (0) 0 4 lane3_15Cuts = true :=
  by decide +kernel

theorem lane3_15Codes : codes true 67 (0) lane3_15Cuts = true :=
  codes_all (n := 4) lane3_15Codes0 (by decide +kernel)

def lane3_16Cuts : Marks := [([(45, .cols .cell .cell), (49, .cols .cell .cell), (52, .cols (.cols .cell (.cols .cell .cell)) .cell), (57, .cols (.cols .cell .cell) .cell), (58,
  .cols .cell (.cols (.cols .cell .cell) .cell)), (60, .cols .cell (.cols .cell .cell)), (62, .cols .cell (.cols (.cols .cell .cell) .cell)), (63,
  .cols .cell .cell), (64, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(5151122, 1124457270, 61), (5152936, 1124805834, 61), (5158151,
  1125935664, 61), (5193832, 1139155698, 57), (5195592, 1140291216, 57), (5216411, 1153733326, 54), (5230799, 1173063003, 49)]),
  ([(55, .cols .cell .cell), (57, .cols (.cols .cell .cell) (.cols .cell .cell)), (59, .cols .cell .cell), (60, .cols .cell .cell), (63, .cols .cell
  .cell), (64, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(6242493, 1139207908, 57)])]

theorem lane3_16Sweep : slices ⟨90, 247, 451, 236, 16, 20, 377, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 13 2) 5 14 16 5 16383 0 8 917504 17
  1048576 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(14, 4), (13,
  4), (12, 4), (11, 4), (10, 4), (9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane3_16Cuts 4 6 = true :=
  by decide +kernel

theorem lane3_16Table : hardAll true 67 (0) [] = true :=
  by decide +kernel

theorem lane3_16Codes0 : codesOn true 67 (0) 0 8 lane3_16Cuts = true :=
  by decide +kernel

theorem lane3_16Codes : codes true 67 (0) lane3_16Cuts = true :=
  codes_all (n := 8) lane3_16Codes0 (by decide +kernel)

end AsIf.Trigamma
