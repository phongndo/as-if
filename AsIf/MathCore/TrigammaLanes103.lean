import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 103, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane13_15Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) .cell)], []),
  ([(2, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([], []),
  ([], [(4994863, 1104981184, 2)]),
  ([(1, .cols .cell .cell)], [(5476113, 1102070827, 3)]),
  ([], []),
  ([(2, .cols .cell (.cols .cell .cell))], []),
  ([(4, .cols .cell .cell)], []),
  ([(1, .cols .cell .cell), (4, .cols .cell .cell)], [(6402839, 1102561978, 3)]),
  ([(2, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell))), (2, .cols .cell (.cols .cell .cell))], [(7235395, 1107526425, 1)]),
  ([(1, .cols .cell .cell)], []),
  ([(1, .cols .cell .cell)], []),
  ([(2, .cols (.cols (.cols .cell .cell) .cell) .cell)], []),
  ([(1, .cols .cell (.cols .cell .cell))], [])]

theorem lane13_15Sweep : slices ⟨90, 153, 283, 152, 16, 10, 283, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 9 0) 8 5 16 8 261151 8 8192 768 7
  896 [(8, 0), (8, 1), (8, 2), (8, 3), (8, 4), (8, 5)] [(5, 4)] [] lane13_15Cuts 16 32 = true :=
  by decide +kernel

theorem lane13_15Table : hardAll true 77 (0) [] = true :=
  by decide +kernel

theorem lane13_15Codes0 : codesOn true 77 (0) 0 4 lane13_15Cuts = true :=
  by decide +kernel

theorem lane13_15Codes : codes true 77 (0) lane13_15Cuts = true :=
  codes_all (n := 4) lane13_15Codes0 (by decide +kernel)

def lane13_16Cuts : Marks := [([(15, .cols .cell .cell), (21, .cols .cell .cell)], [(71632, 1139094821, 17), (142285, 1137392004, 18), (329699, 1151091634, 15), (870355,
  1141000071, 17), (1013664, 1122648118, 21)]),
  ([(13, .cols .cell .cell), (21, .cols .cell .cell), (22, .cols (.cols .cell .cell) (.cols .cell .cell)), (23, .cols .cell .cell)], [(1406874,
  1120946233, 22), (1615832, 1143253561, 16), (2005915, 1121208948, 22)])]

theorem lane13_16Sweep : slices ⟨90, 266, 511, 266, 16, 10, 396, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 14 0) 13 4 16 13 1047567 10 8192
  896 7 1024 [(10, 0), (10, 1), (10, 2), (10, 3), (10, 4)] [(4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane13_16Cuts 0 2 = true :=
  by decide +kernel

theorem lane13_16Table : hardAll true 77 (0) [] = true :=
  by decide +kernel

theorem lane13_16Codes0 : codesOn true 77 (0) 0 8 lane13_16Cuts = true :=
  by decide +kernel

theorem lane13_16Codes : codes true 77 (0) lane13_16Cuts = true :=
  codes_all (n := 8) lane13_16Codes0 (by decide +kernel)

end AsIf.Trigamma
