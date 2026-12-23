import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 76, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane10_17Cuts : Marks := [([(1, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([], []),
  ([(1, .cols .cell (.cols (.cols .cell .cell) .cell))], []),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) .cell)], [(5403664, 1094316780, 1)]),
  ([(1, .cols .cell (.cols .cell .cell))], [(5601079, 1099490155, 0)]),
  ([], [(5969755, 1099707948, 0), (6018510, 1096728308, 1)]),
  ([(1, .cols (.cols .cell (.cols .cell (.cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell) .cell))) .cell)], []),
  ([], []),
  ([(1, .cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell))], [(6771911, 1095136239, 1)]),
  ([], [(6878668, 1096714012, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane10_17Sweep : slices ⟨90, 153, 319, 170, 16, 13, 283, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 9 0) 9 9 16 9 254463 5 1024 5120
  10 6144 [(5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9)] [(9, 2)] [7763637] lane10_17Cuts 16 32 = true :=
  by decide +kernel

theorem lane10_17Table : hardAll true 74 (0) [7763637] = true :=
  by decide +kernel

theorem lane10_17Codes0 : codesOn true 74 (0) 0 6 lane10_17Cuts = true :=
  by decide +kernel

theorem lane10_17Codes : codes true 74 (0) lane10_17Cuts = true :=
  codes_all (n := 6) lane10_17Codes0 (by decide +kernel)

def lane10_18Cuts : Marks := [([], []),
  ([], []),
  ([(5, .cols .cell .cell)], []),
  ([(3, .cols (.cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell)) .cell) .cell)], []),
  ([(5, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([(5, .cols .cell .cell)], []),
  ([], [(2169004, 1102435164, 4)]),
  ([(1, .cols .cell .cell), (3, .cols (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols .cell .cell))], []),
  ([], []),
  ([(3, .cols (.cols .cell (.cols .cell .cell)) .cell), (5, .cols .cell .cell)], [(3094780, 1103328146, 4)]),
  ([], []),
  ([(1, .cols .cell (.cols .cell .cell)), (5, .cols .cell .cell)], []),
  ([(5, .cols .cell .cell)], []),
  ([], [])]

theorem lane10_18Sweep : slices ⟨90, 153, 319, 170, 14, 13, 283, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 9 8 14 9 254207 5 1024 6144
  10 7168 [(5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8)] [(8, 3), (7, 2)] [] lane10_18Cuts 0 16 = true :=
  by decide +kernel

theorem lane10_18Table : hardAll true 74 (0) [] = true :=
  by decide +kernel

theorem lane10_18Codes0 : codesOn true 74 (0) 0 2 lane10_18Cuts = true :=
  by decide +kernel

theorem lane10_18Codes : codes true 74 (0) lane10_18Cuts = true :=
  codes_all (n := 2) lane10_18Codes0 (by decide +kernel)

end AsIf.Trigamma
