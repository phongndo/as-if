import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 74, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane10_11Cuts : Marks := [([(2, .cols .cell .cell)], []),
  ([], [(4540995, 1096607641, 0)]),
  ([(1, .cols .cell .cell), (2, .cols (.cols .cell .cell) (.cols .cell (.cols .cell .cell)))], []),
  ([(2, .cols .cell .cell)], [(5163401, 1098089645, 1)]),
  ([(2, .cols (.cols .cell .cell) .cell)], [(5499141, 1099151195, 1)]),
  ([(2, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([(2, .cols .cell .cell)], []),
  ([(2, .cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell))], [(6294524, 1094269941, 0)]),
  ([(2, .cols .cell .cell)], []),
  ([(2, .cols .cell (.cols .cell .cell))], []),
  ([(2, .cols .cell (.cols .cell (.cols .cell .cell)))], []),
  ([], []),
  ([(2, .cols .cell .cell)], [(7776866, 1096394775, 0)]),
  ([(2, .cols .cell .cell)], []),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols (.cols .cell .cell) .cell)], [])]

theorem lane10_11Sweep : slices ⟨90, 153, 319, 170, 16, 13, 283, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 9 0) 9 9 16 9 254463 5 1024 2048
  10 3072 [(5, 5), (5, 6), (5, 7), (5, 8), (5, 9)] [(9, 2)] [] lane10_11Cuts 16 32 = true :=
  by decide +kernel

theorem lane10_11Table : hardAll true 74 (0) [] = true :=
  by decide +kernel

theorem lane10_11Codes0 : codesOn true 74 (0) 0 5 lane10_11Cuts = true :=
  by decide +kernel

theorem lane10_11Codes : codes true 74 (0) lane10_11Cuts = true :=
  codes_all (n := 5) lane10_11Codes0 (by decide +kernel)

def lane10_12Cuts : Marks := [([(2, .cols .cell .cell)], [(135023, 1092510521, 0)]),
  ([], []),
  ([], []),
  ([(2, .cols .cell .cell)], []),
  ([], []),
  ([], [(1469776, 1093233832, 1)]),
  ([], []),
  ([], [(2084364, 1092868672, 0)]),
  ([], [(2346340, 1093188681, 1)]),
  ([], []),
  ([], [(2666459, 1092480769, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3731421, 1092480619, 0)]),
  ([], [])]

theorem lane10_12Sweep : slices ⟨90, 153, 319, 170, 13, 13, 283, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 9 0) 9 9 13 9 254463 5 1024 3072
  10 4096 [(5, 8), (5, 9)] [(9, 2)] [] lane10_12Cuts 0 16 = true :=
  by decide +kernel

theorem lane10_12Table : hardAll true 74 (0) [] = true :=
  by decide +kernel

theorem lane10_12Codes0 : codesOn true 74 (0) 0 6 lane10_12Cuts = true :=
  by decide +kernel

theorem lane10_12Codes : codes true 74 (0) lane10_12Cuts = true :=
  codes_all (n := 6) lane10_12Codes0 (by decide +kernel)

def lane10_13Cuts : Marks := [([], []),
  ([], []),
  ([(1, .cols .cell .cell)], []),
  ([], [(5041769, 1092735096, 0)]),
  ([], [(5270965, 1093021514, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane10_13Sweep : slices ⟨90, 153, 319, 170, 13, 13, 283, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 9 0) 9 9 13 9 254463 5 1024 3072
  10 4096 [(5, 8), (5, 9)] [(9, 2)] [6393127, 7294151] lane10_13Cuts 16 32 = true :=
  by decide +kernel

theorem lane10_13Table : hardAll true 74 (0) [6393127, 7294151] = true :=
  by decide +kernel

theorem lane10_13Codes0 : codesOn true 74 (0) 0 2 lane10_13Cuts = true :=
  by decide +kernel

theorem lane10_13Codes : codes true 74 (0) lane10_13Cuts = true :=
  codes_all (n := 2) lane10_13Codes0 (by decide +kernel)

end AsIf.Trigamma
