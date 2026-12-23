import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 80, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane11_2Cuts : Marks := [([(3, .cols .cell .cell), (5, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols .cell .cell), (12, .cols .cell (.cols .cell .cell))], [(4252041,
  1121973234, 2), (4309059, 1164561193, 12), (4526141, 1166868651, 13)]),
  ([(5, .cols .cell .cell), (6, .cols .cell .cell), (7, .cols (.cols .cell .cell) .cell), (12, .cols .cell .cell), (15, .cols .cell .cell), (17, .cols
  (.cols (.cols .cell .cell) .cell) .cell)], [(4726893, 1152445635, 10), (4874733, 1116787696, 1), (4878370, 1180881359, 16), (4939891, 1151270038,
  9)]),
  ([(2, .cols .cell .cell), (3, .cols (.cols .cell .cell) .cell), (4, .cols .cell (.cols (.cols .cell .cell) .cell)), (6, .cols .cell .cell), (7, .cols
  .cell .cell), (9, .cols .cell (.cols .cell .cell)), (11, .cols .cell .cell), (12, .cols .cell .cell), (20, .cols (.cols .cell .cell) .cell)],
  [(5296324, 1138492349, 6), (5697555, 1194691986, 19)]),
  ([(5, .cols .cell .cell), (7, .cols (.cols .cell .cell) .cell), (8, .cols .cell .cell)], [(5947814, 1120084851, 2)])]

theorem lane11_2Sweep : slices ⟨90, 198, 411, 216, 16, 12, 328, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 11 0) 11 6 16 11 520255 7 2048 1 9
  512 [(7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (0, 1)] [] lane11_2Cuts 8 12 =
  true :=
  by decide +kernel

theorem lane11_2Table : hardAll true 75 (0) [] = true :=
  by decide +kernel

theorem lane11_2Codes0 : codesOn true 75 (0) 0 10 lane11_2Cuts = true :=
  by decide +kernel

theorem lane11_2Codes : codes true 75 (0) lane11_2Cuts = true :=
  codes_all (n := 10) lane11_2Codes0 (by decide +kernel)

def lane11_3Cuts : Marks := [([(2, .cols .cell .cell), (5, .cols .cell .cell), (8, .cols .cell .cell), (10, .cols .cell .cell), (13, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols .cell .cell), (11, .cols (.cols .cell .cell) .cell), (13, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell), (4, .cols .cell .cell), (6, .cols .cell .cell), (7, .cols (.cols .cell .cell) .cell), (8, .cols .cell .cell), (14, .cols
  .cell .cell)], [(7725190, 1147824507, 8)]),
  ([(3, .cols .cell .cell), (5, .cols .cell (.cols .cell .cell)), (9, .cols .cell .cell), (19, .cols (.cols .cell .cell) .cell)], [(8163687, 1124434978,
  3)])]

theorem lane11_3Sweep : slices ⟨90, 198, 411, 216, 16, 12, 328, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 11 0) 11 6 16 11 520255 7 2048 1 9
  512 [(7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6)] [(0, 6), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (0, 1)] [] lane11_3Cuts 12 16
  = true :=
  by decide +kernel

theorem lane11_3Table : hardAll true 75 (0) [] = true :=
  by decide +kernel

theorem lane11_3Codes0 : codesOn true 75 (0) 0 2 lane11_3Cuts = true :=
  by decide +kernel

theorem lane11_3Codes : codes true 75 (0) lane11_3Cuts = true :=
  codes_all (n := 2) lane11_3Codes0 (by decide +kernel)

end AsIf.Trigamma
