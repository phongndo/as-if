import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 86, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane11_16Cuts : Marks := [([(24, .cols (.cols .cell .cell) .cell), (25, .cols .cell .cell), (30, .cols .cell (.cols .cell .cell))], []),
  ([(17, .cols .cell .cell), (25, .cols .cell .cell), (31, .cols .cell .cell), (32, .cols (.cols (.cols .cell .cell) .cell) .cell)], []),
  ([(27, .cols .cell .cell), (28, .cols (.cols (.cols .cell .cell) .cell) .cell), (32, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(1146490,
  1122192983, 30)]),
  ([(25, .cols .cell .cell), (31, .cols .cell .cell)], [])]

theorem lane11_16Sweep : slices ⟨90, 198, 411, 216, 16, 12, 328, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 11 0) 11 6 16 11 520255 7 2048
  3584 9 4096 [(7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6)] [(6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane11_16Cuts 0 4 =
  true :=
  by decide +kernel

theorem lane11_16Table : hardAll true 75 (0) [] = true :=
  by decide +kernel

theorem lane11_16Codes0 : codesOn true 75 (0) 0 1 lane11_16Cuts = true :=
  by decide +kernel

theorem lane11_16Codes : codes true 75 (0) lane11_16Cuts = true :=
  codes_all (n := 1) lane11_16Codes0 (by decide +kernel)

def lane11_17Cuts : Marks := [([(18, .cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)), (25, .cols .cell .cell), (26, .cols .cell (.cols .cell .cell))], [(2244407,
  1137789257, 26), (2453444, 1167179016, 19)]),
  ([(17, .cols .cell .cell), (30, .cols (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)) .cell)], [(3084075, 1136299274, 26)]),
  ([(21, .cols .cell .cell), (23, .cols .cell .cell), (25, .cols .cell .cell), (26, .cols .cell (.cols .cell .cell))], [(3231439, 1127722354, 28)]),
  ([(27, .cols .cell .cell), (28, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell), (32, .cols (.cols .cell .cell) .cell)], [(3710526,
  1118597267, 31), (3800953, 1147598555, 24)])]

theorem lane11_17Sweep : slices ⟨90, 198, 411, 216, 16, 12, 328, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 11 0) 11 6 16 11 520255 7 2048
  3584 9 4096 [(7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6)] [(6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane11_17Cuts 4 8 =
  true :=
  by decide +kernel

theorem lane11_17Table : hardAll true 75 (0) [] = true :=
  by decide +kernel

theorem lane11_17Codes0 : codesOn true 75 (0) 0 6 lane11_17Cuts = true :=
  by decide +kernel

theorem lane11_17Codes : codes true 75 (0) lane11_17Cuts = true :=
  codes_all (n := 6) lane11_17Codes0 (by decide +kernel)

end AsIf.Trigamma
