import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 28, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane4_17Cuts : Marks := [([], []),
  ([(2, .cols .cell (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell))))], []),
  ([(2, .cols .cell (.cols .cell .cell))], [(5619457, 1099137744, 1)]),
  ([], []),
  ([(2, .cols .cell (.cols .cell .cell))], []),
  ([(1, .cols (.cols .cell .cell) .cell)], [(7160811, 1095487824, 2), (7170042, 1096373406, 2)]),
  ([], []),
  ([(1, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(8244157, 1099427036, 0)])]

theorem lane4_17Sweep : slices ⟨90, 198, 367, 194, 13, 19, 328, byLoss 113⟩ (poles 90 13) (bulk 90 13 10) (slow 90 11 0) 5 14 13 5 16383 0 16 327680
  16 393216 [(0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(14, 4)] [] lane4_17Cuts 8 16 = true :=
  by decide +kernel

theorem lane4_17Table : hardAll true 68 (0) [] = true :=
  by decide +kernel

theorem lane4_17Codes0 : codesOn true 68 (0) 0 4 lane4_17Cuts = true :=
  by decide +kernel

theorem lane4_17Codes : codes true 68 (0) lane4_17Cuts = true :=
  codes_all (n := 4) lane4_17Codes0 (by decide +kernel)

def lane4_18Cuts : Marks := [([], []),
  ([(1, .cols .cell .cell), (3, .cols (.cols (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell) .cell) (.cols .cell .cell)) .cell),
  (5, .cols .cell .cell)], []),
  ([(3, .cols (.cols .cell (.cols .cell .cell)) .cell), (5, .cols .cell .cell)], []),
  ([], [(2017813, 1111245001, 1)]),
  ([(3, .cols .cell (.cols .cell .cell))], []),
  ([(5, .cols .cell .cell)], [(3040395, 1105356150, 3)]),
  ([], []),
  ([(5, .cols .cell .cell)], [(4092324, 1106216517, 3)])]

theorem lane4_18Sweep : slices ⟨90, 198, 395, 208, 14, 19, 328, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 11 0) 5 14 14 5 16383 0 16 393216
  16 458752 [(0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14)] [(14, 3), (13, 2)] [] lane4_18Cuts 0 8 = true :=
  by decide +kernel

theorem lane4_18Table : hardAll true 68 (0) [] = true :=
  by decide +kernel

theorem lane4_18Codes0 : codesOn true 68 (0) 0 3 lane4_18Cuts = true :=
  by decide +kernel

theorem lane4_18Codes : codes true 68 (0) lane4_18Cuts = true :=
  codes_all (n := 3) lane4_18Codes0 (by decide +kernel)

def lane4_19Cuts : Marks := [([(3, .cols (.cols .cell .cell) .cell), (5, .cols .cell .cell)], []),
  ([(5, .cols .cell .cell)], [(5166782, 1112240438, 1)]),
  ([], [(5681377, 1109598352, 2), (5696473, 1114210257, 0)]),
  ([(3, .cols .cell .cell)], [(6207323, 1109986470, 2)]),
  ([(1, .cols .cell .cell), (4, .cols .cell .cell)], [(6728790, 1109340225, 2), (6736805, 1111364835, 1), (6740507, 1112527019, 1), (6745793,
  1114518553, 0)]),
  ([(1, .cols .cell .cell), (3, .cols .cell (.cols .cell .cell))], []),
  ([], [(7758081, 1105145016, 3)]),
  ([(3, .cols .cell .cell)], [(8306470, 1110485906, 2)])]

theorem lane4_19Sweep : slices ⟨90, 198, 395, 208, 14, 19, 328, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 11 0) 5 14 14 5 16383 0 16 393216
  16 458752 [(0, 12), (0, 13), (0, 14)] [(14, 3), (13, 2)] [] lane4_19Cuts 8 16 = true :=
  by decide +kernel

theorem lane4_19Table : hardAll true 68 (0) [] = true :=
  by decide +kernel

theorem lane4_19Codes0 : codesOn true 68 (0) 0 10 lane4_19Cuts = true :=
  by decide +kernel

theorem lane4_19Codes : codes true 68 (0) lane4_19Cuts = true :=
  codes_all (n := 10) lane4_19Codes0 (by decide +kernel)

end AsIf.Trigamma
