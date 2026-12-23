import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 101, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane13_11Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [(6118001, 1093830104, 0)]),
  ([], []),
  ([], [(7109203, 1093180556, 0)]),
  ([], [(7434872, 1094019303, 0)]),
  ([], [])]

theorem lane13_11Sweep : slices ⟨90, 198, 373, 197, 13, 10, 328, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 11 0) 10 6 13 10 523327 9 8192 512
  7 640 [(9, 6)] [(6, 2)] [] lane13_11Cuts 8 16 = true :=
  by decide +kernel

theorem lane13_11Table : hardAll true 77 (0) [] = true :=
  by decide +kernel

theorem lane13_11Codes0 : codesOn true 77 (0) 0 3 lane13_11Cuts = true :=
  by decide +kernel

theorem lane13_11Codes : codes true 77 (0) lane13_11Cuts = true :=
  codes_all (n := 3) lane13_11Codes0 (by decide +kernel)

def lane13_12Cuts : Marks := [([(1, .cols (.cols .cell .cell) .cell)], [(403125, 1096462934, 2)]),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols .cell .cell), (2, .cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell)))], [(1092261, 1095660199, 2), (1307328, 1097099807, 1)]),
  ([(2, .cols .cell (.cols .cell .cell))], [(1733333, 1098547012, 1)]),
  ([], []),
  ([(2, .cols .cell (.cols .cell .cell)), (4, .cols (.cols (.cols .cell (.cols (.cols .cell (.rows .cell .cell)) .cell)) .cell) .cell)], []),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell)))], [(3655418, 1100500629, 0)]),
  ([], [(3838663, 1097546049, 1)])]

theorem lane13_12Sweep : slices ⟨90, 198, 373, 197, 13, 10, 328, byLoss 113⟩ (poles 90 13) (bulk 90 13 10) (slow 90 11 0) 10 5 13 10 523295 9 8192 640
  7 768 [(8, 0), (9, 0), (9, 1), (9, 2), (9, 3), (9, 4), (9, 5)] [(5, 4)] [] lane13_12Cuts 0 8 = true :=
  by decide +kernel

theorem lane13_12Table : hardAll true 77 (0) [] = true :=
  by decide +kernel

theorem lane13_12Codes0 : codesOn true 77 (0) 0 6 lane13_12Cuts = true :=
  by decide +kernel

theorem lane13_12Codes : codes true 77 (0) lane13_12Cuts = true :=
  codes_all (n := 6) lane13_12Codes0 (by decide +kernel)

end AsIf.Trigamma
