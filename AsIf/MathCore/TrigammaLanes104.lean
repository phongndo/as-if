import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 104, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane13_17Cuts : Marks := [([(14, .cols .cell .cell), (15, .cols .cell .cell), (21, .cols .cell (.cols (.cols .cell .cell) .cell)), (23, .cols .cell .cell)], []),
  ([(14, .cols .cell (.cols .cell .cell)), (15, .cols .cell .cell), (16, .cols .cell .cell), (20, .cols .cell .cell), (21, .cols .cell .cell), (22,
  .cols .cell (.cols .cell .cell)), (23, .cols .cell .cell)], [(3416983, 1120202671, 22), (4019117, 1125878536, 21)])]

theorem lane13_17Sweep : slices ⟨90, 266, 511, 266, 16, 10, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 13 4 16 13 1047567 10 8192
  896 7 1024 [(10, 0), (10, 1), (10, 2), (10, 3), (10, 4)] [(4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane13_17Cuts 2 4 = true :=
  by decide +kernel

theorem lane13_17Table : hardAll true 77 (0) [] = true :=
  by decide +kernel

theorem lane13_17Codes0 : codesOn true 77 (0) 0 2 lane13_17Cuts = true :=
  by decide +kernel

theorem lane13_17Codes : codes true 77 (0) lane13_17Cuts = true :=
  codes_all (n := 2) lane13_17Codes0 (by decide +kernel)

def lane13_18Cuts : Marks := [([(16, .cols (.cols .cell .cell) .cell), (18, .cols (.cols .cell .cell) .cell), (22, .cols .cell (.cols .cell .cell))], [(5176253, 1131210714, 20),
  (5220317, 1146540488, 16)]),
  ([(12, .cols .cell .cell), (17, .cols .cell .cell), (19, .cols .cell .cell), (20, .cols (.cols .cell .cell) .cell), (21, .cols .cell .cell)],
  [(5261209, 1120691145, 22), (5436327, 1124579324, 21), (5501848, 1120443384, 22), (5616554, 1125194938, 21), (5842925, 1161150196, 12), (5843949,
  1161150197, 12)])]

theorem lane13_18Sweep : slices ⟨90, 266, 511, 266, 16, 10, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 13 4 16 13 1047567 10 8192
  896 7 1024 [(10, 0), (10, 1), (10, 2), (10, 3), (10, 4)] [(4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane13_18Cuts 4 6 = true :=
  by decide +kernel

theorem lane13_18Table : hardAll true 77 (0) [] = true :=
  by decide +kernel

theorem lane13_18Codes0 : codesOn true 77 (0) 0 8 lane13_18Cuts = true :=
  by decide +kernel

theorem lane13_18Codes : codes true 77 (0) lane13_18Cuts = true :=
  codes_all (n := 8) lane13_18Codes0 (by decide +kernel)

end AsIf.Trigamma
