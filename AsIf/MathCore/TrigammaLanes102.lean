import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 102, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane13_13Cuts : Marks := [([(2, .cols (.cols .cell .cell) (.cols .cell .cell))], [(4225676, 1094650550, 3), (4297413, 1097415105, 1), (4534987, 1097816616, 1), (4584160,
  1099178620, 0), (4691663, 1098099216, 1)]),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([(1, .cols .cell .cell)], [(6253273, 1098862506, 1)]),
  ([], []),
  ([(2, .cols .cell .cell)], [(7125759, 1100804923, 0)]),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols .cell .cell)], [(7902905, 1096685962, 2)])]

theorem lane13_13Sweep : slices ⟨90, 198, 373, 197, 13, 10, 328, byLoss 113⟩ (poles 90 13) (bulk 90 13 10) (slow 90 11 0) 10 5 13 10 523295 9 8192 640
  7 768 [(9, 3), (9, 4), (9, 5)] [(5, 4)] [] lane13_13Cuts 8 16 = true :=
  by decide +kernel

theorem lane13_13Table : hardAll true 77 (0) [] = true :=
  by decide +kernel

theorem lane13_13Codes0 : codesOn true 77 (0) 0 8 lane13_13Cuts = true :=
  by decide +kernel

theorem lane13_13Codes : codes true 77 (0) lane13_13Cuts = true :=
  codes_all (n := 8) lane13_13Codes0 (by decide +kernel)

def lane13_14Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([(1, .cols .cell .cell)], [(1018659, 1103670802, 2)]),
  ([(2, .cols (.cols .cell .cell) .cell)], []),
  ([(2, .cols (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell) .cell)], []),
  ([(3, .cols .cell .cell)], [(1710850, 1100996594, 3)]),
  ([(4, .cols .cell .cell)], []),
  ([(2, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(2331437, 1104746834, 2)]),
  ([(4, .cols .cell .cell)], []),
  ([(1, .cols .cell .cell), (2, .cols .cell (.cols .cell .cell))], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))], [(3076939, 1108216352, 1), (3107696, 1113060852, 0)]),
  ([(1, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], [(3456885, 1114029239, 0)]),
  ([(4, .cols .cell .cell)], []),
  ([(2, .cols .cell (.cols .cell .cell))], [])]

theorem lane13_14Sweep : slices ⟨90, 153, 283, 152, 16, 10, 283, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 9 0) 8 5 16 8 261151 8 8192 768 7
  896 [(8, 0), (8, 1), (8, 2), (8, 3), (8, 4), (8, 5)] [(5, 4)] [] lane13_14Cuts 0 16 = true :=
  by decide +kernel

theorem lane13_14Table : hardAll true 77 (0) [] = true :=
  by decide +kernel

theorem lane13_14Codes0 : codesOn true 77 (0) 0 6 lane13_14Cuts = true :=
  by decide +kernel

theorem lane13_14Codes : codes true 77 (0) lane13_14Cuts = true :=
  codes_all (n := 6) lane13_14Codes0 (by decide +kernel)

end AsIf.Trigamma
