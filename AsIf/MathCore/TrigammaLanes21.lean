import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 21, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane3_13Cuts : Marks := [([(1, .cols (.cols (.cols .cell .cell) .cell) .cell), (6, .cols .cell .cell)], []),
  ([(1, .cols .cell (.cols .cell .cell)), (6, .cols .cell .cell)], [(6050628, 1102342048, 5)]),
  ([(6, .cols .cell .cell)], []),
  ([(3, .cols .cell .cell), (4, .cols (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell) (.cols .cell .cell)) .cell), (6, .cols .cell
  .cell)], [])]

theorem lane3_13Sweep : slices ⟨90, 247, 391, 206, 13, 20, 377, byLoss 113⟩ (poles 90 13) (bulk 90 13 10) (slow 90 13 2) 6 15 13 6 32767 0 8 786432 17
  917504 [(0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (0, 15)] [(15, 2), (14, 4)] [] lane3_13Cuts 4 8 = true :=
  by decide +kernel

theorem lane3_13Table : hardAll true 67 (0) [] = true :=
  by decide +kernel

theorem lane3_13Codes0 : codesOn true 67 (0) 0 1 lane3_13Cuts = true :=
  by decide +kernel

theorem lane3_13Codes : codes true 67 (0) lane3_13Cuts = true :=
  codes_all (n := 1) lane3_13Codes0 (by decide +kernel)

def lane3_14Cuts : Marks := [([(46, .cols .cell .cell), (53, .cols .cell .cell), (54, .cols .cell .cell), (61, .cols .cell (.cols .cell (.cols .cell .cell))), (63, .cols .cell
  .cell)], [(932015, 1118331503, 63)]),
  ([(30, .cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell), (45, .cols .cell .cell), (49, .cols (.cols .cell .cell) .cell), (53, .cols (.cols
  .cell .cell) .cell), (54, .cols .cell (.cols (.cols .cell .cell) .cell)), (56, .cols .cell (.cols .cell .cell)), (57, .cols (.cols .cell .cell)
  .cell), (59, .cols .cell .cell), (61, .cols .cell .cell), (64, .cols (.cols .cell .cell) .cell)], [(2004652, 1124319164, 61), (2082856, 1168652397,
  50), (2084312, 1171292846, 50)])]

theorem lane3_14Sweep : slices ⟨90, 247, 451, 236, 16, 20, 377, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 13 2) 5 14 16 5 16383 0 8 917504 17
  1048576 [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(14, 4), (13,
  4), (12, 4), (11, 4), (10, 4), (9, 4), (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane3_14Cuts 0 2 = true :=
  by decide +kernel

theorem lane3_14Table : hardAll true 67 (0) [] = true :=
  by decide +kernel

theorem lane3_14Codes0 : codesOn true 67 (0) 0 4 lane3_14Cuts = true :=
  by decide +kernel

theorem lane3_14Codes : codes true 67 (0) lane3_14Cuts = true :=
  codes_all (n := 4) lane3_14Codes0 (by decide +kernel)

end AsIf.Trigamma
