import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 66, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane9_11Cuts : Marks := [([(1, .cols .cell .cell), (2, .cols .cell .cell)], [(4216544, 1094867440, 0)]),
  ([(2, .cols .cell .cell)], [(4641511, 1098285628, 1)]),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols .cell .cell)], [(5395999, 1095351273, 0)]),
  ([], [(5658125, 1095399676, 0)]),
  ([(2, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell)], []),
  ([(2, .cols .cell (.cols .cell (.cols .cell .cell)))], []),
  ([(2, .cols (.cols (.cols .cell .cell) .cell) .cell)], []),
  ([(2, .cols .cell .cell)], []),
  ([(2, .cols .cell .cell)], [(7820432, 1096572293, 0)]),
  ([(1, .cols .cell .cell), (2, .cols .cell .cell)], [(8000185, 1098502819, 1)]),
  ([(2, .cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell))], [(8180013, 1099798699, 1), (8360002, 1100612109, 1)])]

theorem lane9_11Sweep : slices ⟨90, 153, 331, 176, 16, 14, 283, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 9 0) 9 10 16 9 246783 4 512 4096 11
  6144 [(4, 6), (4, 7), (4, 8), (4, 9), (4, 10)] [(10, 2)] [] lane9_11Cuts 16 32 = true :=
  by decide +kernel

theorem lane9_11Table : hardAll true 73 (0) [] = true :=
  by decide +kernel

theorem lane9_11Codes0 : codesOn true 73 (0) 0 8 lane9_11Cuts = true :=
  by decide +kernel

theorem lane9_11Codes : codes true 73 (0) lane9_11Cuts = true :=
  codes_all (n := 8) lane9_11Codes0 (by decide +kernel)

def lane9_12Cuts : Marks := [([], [(40400, 1092597675, 0)]),
  ([], [(416045, 1093731558, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1382835, 1093534426, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([(2, .cols (.cols (.cols .cell .cell) .cell) .cell)], []),
  ([(2, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], [(3643863, 1093485144, 1)]),
  ([(2, .cols (.cols .cell .cell) .cell)], []),
  ([], [])]

theorem lane9_12Sweep : slices ⟨90, 153, 319, 170, 13, 14, 283, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 9 0) 9 10 13 9 246783 4 512 6144 11
  8192 [(4, 7), (4, 8), (4, 9), (4, 10)] [(10, 2)] [] lane9_12Cuts 0 16 = true :=
  by decide +kernel

theorem lane9_12Table : hardAll true 73 (0) [] = true :=
  by decide +kernel

theorem lane9_12Codes0 : codesOn true 73 (0) 0 4 lane9_12Cuts = true :=
  by decide +kernel

theorem lane9_12Codes : codes true 73 (0) lane9_12Cuts = true :=
  codes_all (n := 4) lane9_12Codes0 (by decide +kernel)

def lane9_13Cuts : Marks := [([], []),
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
  ([], []),
  ([(2, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane9_13Sweep : slices ⟨90, 153, 319, 170, 13, 14, 283, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 9 0) 9 10 13 9 246783 4 512 6144 11
  8192 [(4, 9), (4, 10)] [(10, 2)] [5234576, 7085376] lane9_13Cuts 16 32 = true :=
  by decide +kernel

theorem lane9_13Table : hardAll true 73 (0) [5234576, 7085376] = true :=
  by decide +kernel

theorem lane9_13Codes0 : codesOn true 73 (0) 0 0 lane9_13Cuts = true :=
  by decide +kernel

theorem lane9_13Codes : codes true 73 (0) lane9_13Cuts = true :=
  codes_all (n := 0) lane9_13Codes0 (by decide +kernel)

end AsIf.Trigamma
