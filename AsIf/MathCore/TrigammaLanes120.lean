import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 120, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane15_14Cuts : Marks := [([], []),
  ([(1, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([(1, .cols .cell .cell), (4, .cols .cell .cell)], []),
  ([], []),
  ([], [(1668830, 1114662417, 0)]),
  ([], []),
  ([], [(2253258, 1104189779, 2)]),
  ([], [(2517190, 1102647705, 3)]),
  ([], []),
  ([], []),
  ([(1, .cols .cell .cell)], []),
  ([(1, .cols .cell .cell), (4, .cols .cell .cell)], [(3441886, 1114662419, 0)]),
  ([(1, .cols .cell (.cols .cell .cell)), (4, .cols .cell .cell)], []),
  ([], [])]

theorem lane15_14Sweep : slices ⟨90, 153, 283, 152, 16, 8, 283, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 9 0) 8 3 16 8 261895 10 32768 192 5
  224 [(10, 1), (10, 2), (10, 3)] [(3, 4)] [] lane15_14Cuts 0 16 = true :=
  by decide +kernel

theorem lane15_14Table : hardAll true 79 (0) [] = true :=
  by decide +kernel

theorem lane15_14Codes0 : codesOn true 79 (0) 0 4 lane15_14Cuts = true :=
  by decide +kernel

theorem lane15_14Codes : codes true 79 (0) lane15_14Cuts = true :=
  codes_all (n := 4) lane15_14Codes0 (by decide +kernel)

def lane15_15Cuts : Marks := [([], []),
  ([(2, .cols .cell (.cols .cell .cell))], [(4625873, 1107607835, 1)]),
  ([(4, .cols .cell .cell)], []),
  ([(1, .cols .cell .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([(1, .cols .cell .cell)], []),
  ([(2, .cols (.cols (.cols .cell .cell) .cell) .cell)], []),
  ([], []),
  ([(1, .cols .cell .cell)], []),
  ([(1, .cols .cell .cell)], []),
  ([(2, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(7043292, 1113060872, 0)]),
  ([(4, .cols .cell .cell)], []),
  ([], [(7467969, 1101128429, 3)]),
  ([], [(7624916, 1108696677, 1), (7626184, 1103376413, 2)]),
  ([], []),
  ([], [(8255955, 1108309209, 1)])]

theorem lane15_15Sweep : slices ⟨90, 153, 283, 152, 16, 8, 283, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 9 0) 8 3 16 8 261895 10 32768 192 5
  224 [(10, 0), (10, 1), (10, 2), (10, 3)] [(3, 4)] [] lane15_15Cuts 16 32 = true :=
  by decide +kernel

theorem lane15_15Table : hardAll true 79 (0) [] = true :=
  by decide +kernel

theorem lane15_15Codes0 : codesOn true 79 (0) 0 6 lane15_15Cuts = true :=
  by decide +kernel

theorem lane15_15Codes : codes true 79 (0) lane15_15Cuts = true :=
  codes_all (n := 6) lane15_15Codes0 (by decide +kernel)

def lane15_16Cuts : Marks := [([(6, .rows (.rows .cell (.rows .cell (.rows .cell (.rows (.rows .cell (.rows (.rows (.rows .cell (.rows (.rows .cell .cell) .cell)) .cell) .cell))
  .cell)))) .cell), (13, .cols .cell .cell), (18, .cols (.cols .cell .cell) .cell)], [(476922, 1155790748, 5), (477178, 1155790748, 5), (477434,
  1155790749, 5), (477690, 1155790749, 5), (477946, 1155790749, 5)]),
  ([(18, .cols (.cols .cell .cell) .cell)], [(1941231, 1130763836, 13)])]

theorem lane15_16Sweep : slices ⟨90, 266, 511, 266, 14, 8, 396, byLoss 113⟩ (poles 90 14) (bulk 90 14 10) (slow 90 14 0) 13 2 14 13 1048323 12 32768
  224 5 256 [(1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (12, 1), (12, 2)] [(2, 3), (1, 5), (0,
  10)] [] lane15_16Cuts 0 2 = true :=
  by decide +kernel

theorem lane15_16Table : hardAll true 79 (0) [] = true :=
  by decide +kernel

theorem lane15_16Codes0 : codesOn true 79 (0) 0 6 lane15_16Cuts = true :=
  by decide +kernel

theorem lane15_16Codes : codes true 79 (0) lane15_16Cuts = true :=
  codes_all (n := 6) lane15_16Codes0 (by decide +kernel)

end AsIf.Trigamma
