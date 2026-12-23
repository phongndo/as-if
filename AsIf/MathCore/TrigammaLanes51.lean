import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 51, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane7_15Cuts : Marks := [([], [(4300190, 1093971257, 0), (4300572, 1094142064, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(6919920, 1093340321, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane7_15Sweep : slices ⟨90, 153, 319, 170, 13, 16, 283, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 9 0) 9 12 13 9 200703 2 128 32768
  13 40960 [(2, 12)] [(12, 2)] [] lane7_15Cuts 16 32 = true :=
  by decide +kernel

theorem lane7_15Table : hardAll true 71 (0) [] = true :=
  by decide +kernel

theorem lane7_15Codes0 : codesOn true 71 (0) 0 3 lane7_15Cuts = true :=
  by decide +kernel

theorem lane7_15Codes : codes true 71 (0) lane7_15Cuts = true :=
  codes_all (n := 3) lane7_15Codes0 (by decide +kernel)

def lane7_16Cuts : Marks := [([], []),
  ([], []),
  ([], [(572017, 1099625237, 0)]),
  ([], []),
  ([], []),
  ([(2, .cols .cell (.cols .cell .cell))], [(1486179, 1096486046, 2)]),
  ([(2, .cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))], [(1683083, 1096746374, 2)]),
  ([], []),
  ([(2, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([], []),
  ([(2, .cols .cell (.cols .cell (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell)))], [(3122819, 1095178541, 2)]),
  ([(1, .cols .cell .cell)], []),
  ([], [(3649033, 1096631625, 2)]),
  ([], []),
  ([(2, .cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))], [])]

theorem lane7_16Sweep : slices ⟨90, 156, 343, 182, 14, 16, 286, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 9 12 14 9 200703 2 128 40960
  13 49152 [(2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12)] [(12, 1), (11, 2)] [] lane7_16Cuts 0 16 = true :=
  by decide +kernel

theorem lane7_16Table : hardAll true 71 (0) [] = true :=
  by decide +kernel

theorem lane7_16Codes0 : codesOn true 71 (0) 0 5 lane7_16Cuts = true :=
  by decide +kernel

theorem lane7_16Codes : codes true 71 (0) lane7_16Cuts = true :=
  codes_all (n := 5) lane7_16Codes0 (by decide +kernel)

end AsIf.Trigamma
