import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 87, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane11_18Cuts : Marks := [([(22, .cols (.cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell))) .cell), (25, .cols .cell .cell), (31, .cols .cell .cell)], [(4308925,
  1164561192, 20), (4526019, 1166868651, 19)]),
  ([(16, .cols .cell .cell), (19, .cols .cell .cell), (25, .cols .cell .cell), (29, .cols .cell .cell)], [(4878302, 1180881359, 16)]),
  ([(13, .cols .cell .cell), (19, .cols .cell .cell), (22, .cols .cell (.cols .cell .cell)), (23, .cols .cell .cell), (29, .cols .cell .cell), (31,
  .cols .cell .cell)], [(5697517, 1194691986, 12)]),
  ([(24, .cols (.cols .cell .cell) .cell), (27, .cols .cell .cell), (29, .cols .cell .cell)], [])]

theorem lane11_18Sweep : slices ⟨90, 198, 411, 216, 16, 12, 328, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 11 0) 11 6 16 11 520255 7 2048
  3584 9 4096 [(7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6)] [(6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane11_18Cuts 8 12
  = true :=
  by decide +kernel

theorem lane11_18Table : hardAll true 75 (0) [] = true :=
  by decide +kernel

theorem lane11_18Codes0 : codesOn true 75 (0) 0 4 lane11_18Cuts = true :=
  by decide +kernel

theorem lane11_18Codes : codes true 75 (0) lane11_18Cuts = true :=
  codes_all (n := 4) lane11_18Codes0 (by decide +kernel)

def lane11_19Cuts : Marks := [([(25, .cols .cell .cell), (29, .cols .cell .cell)], [(6770425, 1131798234, 28)]),
  ([(15, .cols .cell .cell), (21, .cols .cell .cell), (22, .cols (.cols .cell .cell) .cell), (23, .cols .cell .cell), (25, .cols .cell .cell), (26,
  .cols .cell (.cols (.cols .cell .cell) .cell)), (29, .cols .cell (.cols .cell .cell))], [(7008112, 1145772181, 24)]),
  ([(15, .cols .cell .cell), (24, .cols .cell (.cols .cell .cell)), (25, .cols .cell .cell), (29, .cols .cell .cell)], [(7356288, 1149266297, 23)]),
  ([(14, .cols .cell .cell), (26, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell), (27, .cols .cell .cell)], [(7921267, 1121687945, 30)])]

theorem lane11_19Sweep : slices ⟨90, 198, 411, 216, 16, 12, 328, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 11 0) 11 6 16 11 520255 7 2048
  3584 9 4096 [(7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6)] [(6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane11_19Cuts 12 16
  = true :=
  by decide +kernel

theorem lane11_19Table : hardAll true 75 (0) [] = true :=
  by decide +kernel

theorem lane11_19Codes0 : codesOn true 75 (0) 0 4 lane11_19Cuts = true :=
  by decide +kernel

theorem lane11_19Codes : codes true 75 (0) lane11_19Cuts = true :=
  codes_all (n := 4) lane11_19Codes0 (by decide +kernel)

end AsIf.Trigamma
