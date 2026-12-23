import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 18, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane3_5Cuts : Marks := [([(3, .cols .cell .cell), (5, .cols .cell .cell)], [(4453693, 1101000667, 0)]),
  ([(2, .cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) .cell), (5, .cols (.cols .cell .cell) .cell), (6, .cols (.cols (.cols .cell
  .cell) .cell) .cell)], [(5444198, 1106562175, 1)]),
  ([(3, .cols .cell (.cols .cell .cell))], [(6429304, 1114950760, 5), (6552912, 1100875378, 0)]),
  ([(2, .cols .cell .cell), (3, .cols .cell .cell), (5, .cols .cell .cell)], [(7595194, 1101286519, 0)])]

theorem lane3_5Sweep : slices ⟨90, 247, 391, 206, 13, 20, 377, byLoss 113⟩ (poles 90 13) (bulk 90 13 10) (slow 90 13 2) 6 15 13 6 32767 0 8 131072 17
  262144 [(0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (0, 15)] [(14, 4), (15, 2)] [5463511, 5464465] lane3_5Cuts 4 8 = true :=
  by decide +kernel

theorem lane3_5Table : hardAll true 67 (0) [5463511, 5464465] = true :=
  by decide +kernel

theorem lane3_5Codes0 : codesOn true 67 (0) 0 5 lane3_5Cuts = true :=
  by decide +kernel

theorem lane3_5Codes : codes true 67 (0) lane3_5Cuts = true :=
  codes_all (n := 5) lane3_5Codes0 (by decide +kernel)

def lane3_6Cuts : Marks := [([], [(326254, 1097067150, 4), (330241, 1096829640, 3)]),
  ([(6, .cols .cell .cell)], [(1323362, 1100086301, 7)]),
  ([], [(2399719, 1098727209, 5), (2406310, 1098229009, 5), (2409686, 1097987187, 4)]),
  ([(6, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell)], [(3474107, 1096969467, 3), (3483200, 1096453448, 3), (3512097, 1095103059, 1),
  (3516661, 1094924538, 1)])]

theorem lane3_6Sweep : slices ⟨90, 247, 283, 152, 10, 20, 377, byLoss 113⟩ (poles 90 10) (bulk 90 13 10) (slow 90 13 2) 5 14 10 5 16383 0 8 262144 17
  393216 [(0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(14, 8)] [] lane3_6Cuts 0 4 = true :=
  by decide +kernel

theorem lane3_6Table : hardAll true 67 (0) [] = true :=
  by decide +kernel

theorem lane3_6Codes0 : codesOn true 67 (0) 0 10 lane3_6Cuts = true :=
  by decide +kernel

theorem lane3_6Codes : codes true 67 (0) lane3_6Cuts = true :=
  codes_all (n := 10) lane3_6Codes0 (by decide +kernel)

def lane3_7Cuts : Marks := [([(5, .cols .cell .cell)], [(4573556, 1094627258, 0)]),
  ([(5, .cols .cell .cell)], [(5580849, 1096439445, 3)]),
  ([], [(6615780, 1097233868, 4)]),
  ([(5, .cols .cell .cell), (6, .cols .cell (.cols (.cols .cell .cell) .cell))], [(7617064, 1099988230, 7), (7654438, 1097887492, 4), (7723603,
  1094495016, 0)])]

theorem lane3_7Sweep : slices ⟨90, 247, 283, 152, 10, 20, 377, byLoss 113⟩ (poles 90 10) (bulk 90 13 10) (slow 90 13 2) 5 14 10 5 16383 0 8 262144 17
  393216 [(0, 11), (0, 12), (0, 13), (0, 14)] [(14, 8)] [] lane3_7Cuts 4 8 = true :=
  by decide +kernel

theorem lane3_7Table : hardAll true 67 (0) [] = true :=
  by decide +kernel

theorem lane3_7Codes0 : codesOn true 67 (0) 0 6 lane3_7Cuts = true :=
  by decide +kernel

theorem lane3_7Codes : codes true 67 (0) lane3_7Cuts = true :=
  codes_all (n := 6) lane3_7Codes0 (by decide +kernel)

end AsIf.Trigamma
