import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 75, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane10_14Cuts : Marks := [([], []),
  ([], [(381655, 1093326513, 0)]),
  ([], []),
  ([], [(1037007, 1093307045, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1913406, 1092996752, 0), (2003385, 1092780377, 1), (2069224, 1093369059, 0)]),
  ([], []),
  ([], []),
  ([], [(2846893, 1092524384, 1)]),
  ([], []),
  ([], []),
  ([], [(3543592, 1092956723, 0)]),
  ([], []),
  ([], [])]

theorem lane10_14Sweep : slices ⟨90, 153, 319, 170, 13, 13, 283, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 9 0) 9 9 13 9 254463 5 1024 4096
  10 5120 [(5, 9)] [(9, 2)] [2773549] lane10_14Cuts 0 16 = true :=
  by decide +kernel

theorem lane10_14Table : hardAll true 74 (0) [2773549] = true :=
  by decide +kernel

theorem lane10_14Codes0 : codesOn true 74 (0) 0 7 lane10_14Cuts = true :=
  by decide +kernel

theorem lane10_14Codes : codes true 74 (0) lane10_14Cuts = true :=
  codes_all (n := 7) lane10_14Codes0 (by decide +kernel)

def lane10_15Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [(5116511, 1093060511, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(6574889, 1093542611, 0)]),
  ([(1, .cols .cell (.cols .cell .cell))], [(6902745, 1094108339, 0), (6976406, 1093875478, 0), (6984483, 1093525866, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7975724, 1093551099, 0), (8015875, 1092478953, 1)]),
  ([], [])]

theorem lane10_15Sweep : slices ⟨90, 153, 319, 170, 13, 13, 283, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 9 0) 9 9 13 9 254463 5 1024 4096
  10 5120 [(5, 7), (5, 8), (5, 9)] [(9, 2)] [7614963] lane10_15Cuts 16 32 = true :=
  by decide +kernel

theorem lane10_15Table : hardAll true 74 (0) [7614963] = true :=
  by decide +kernel

theorem lane10_15Codes0 : codesOn true 74 (0) 0 7 lane10_15Cuts = true :=
  by decide +kernel

theorem lane10_15Codes : codes true 74 (0) lane10_15Cuts = true :=
  codes_all (n := 7) lane10_15Codes0 (by decide +kernel)

def lane10_16Cuts : Marks := [([(1, .cols (.cols .cell .cell) .cell)], []),
  ([], [(341244, 1095413458, 1)]),
  ([], []),
  ([(1, .cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell))], []),
  ([], [(1308108, 1096713689, 1)]),
  ([(1, .cols (.cols .cell (.cols .cell (.cols .cell (.cols .cell .cell)))) .cell)], []),
  ([], []),
  ([], []),
  ([(1, .cols (.cols .cell (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell))) .cell)], []),
  ([], []),
  ([], [(2716981, 1095734980, 1)]),
  ([], []),
  ([], [(3389089, 1098479224, 0)]),
  ([], [(3577831, 1100673016, 0)]),
  ([], [(3904881, 1096100639, 1)]),
  ([], [(3946371, 1099963591, 0)])]

theorem lane10_16Sweep : slices ⟨90, 153, 319, 170, 16, 13, 283, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 9 0) 9 9 16 9 254463 5 1024 5120
  10 6144 [(5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9)] [(9, 2)] [] lane10_16Cuts 0 16 = true :=
  by decide +kernel

theorem lane10_16Table : hardAll true 74 (0) [] = true :=
  by decide +kernel

theorem lane10_16Codes0 : codesOn true 74 (0) 0 7 lane10_16Cuts = true :=
  by decide +kernel

theorem lane10_16Codes : codes true 74 (0) lane10_16Cuts = true :=
  codes_all (n := 7) lane10_16Codes0 (by decide +kernel)

end AsIf.Trigamma
