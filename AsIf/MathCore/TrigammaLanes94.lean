import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 94, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane12_15Cuts : Marks := [([], [(4410943, 1103328437, 4)]),
  ([], []),
  ([], []),
  ([(3, .cols (.cols (.cols .cell .cell) .cell) .cell)], []),
  ([(3, .cols .cell (.cols .cell .cell)), (5, .cols .cell .cell)], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))], []),
  ([(5, .cols .cell .cell)], []),
  ([], []),
  ([], [(6348388, 1105345784, 3)]),
  ([(1, .cols .cell (.cols .cell .cell))], [(6758035, 1108079960, 2)]),
  ([], []),
  ([(5, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([(3, .cols .cell (.cols .cell .cell))], []),
  ([(5, .cols .cell .cell)], [])]

theorem lane12_15Sweep : slices ⟨90, 153, 319, 170, 14, 11, 283, byLoss 113⟩ (poles 90 14) (bulk 90 13 10) (slow 90 9 0) 9 6 14 9 260159 7 4096 1536 8
  1792 [(7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6)] [(6, 3), (5, 2)] [] lane12_15Cuts 16 32 = true :=
  by decide +kernel

theorem lane12_15Table : hardAll true 76 (0) [] = true :=
  by decide +kernel

theorem lane12_15Codes0 : codesOn true 76 (0) 0 3 lane12_15Cuts = true :=
  by decide +kernel

theorem lane12_15Codes : codes true 76 (0) lane12_15Cuts = true :=
  codes_all (n := 3) lane12_15Codes0 (by decide +kernel)

def lane12_16Cuts : Marks := [([(13, .cols .cell .cell), (21, .cols .cell .cell), (28, .cols .cell .cell)], [(57307, 1161801990, 16)]),
  ([(20, .cols (.cols (.cols .cell .cell) .cell) .cell), (25, .cols .cell .cell), (26, .cols .cell (.cols (.cols .cell .cell) .cell)), (28, .cols .cell
  .cell)], [(694256, 1182795413, 11), (776048, 1129158646, 24), (825252, 1140419759, 21)]),
  ([(12, .cols .cell .cell), (18, .cols (.cols .cell .cell) .cell), (25, .cols .cell .cell), (26, .cols .cell (.cols .cell .cell))], []),
  ([(17, .cols .cell .cell), (21, .cols .cell .cell), (25, .cols .cell (.cols .cell .cell)), (26, .cols .cell (.cols .cell .cell))], [])]

theorem lane12_16Sweep : slices ⟨90, 198, 411, 216, 16, 11, 328, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 11 0) 11 5 16 11 522271 8 4096
  1792 8 2048 [(8, 0), (8, 1), (8, 2), (8, 3), (8, 4), (8, 5)] [(5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane12_16Cuts 0 4 = true :=
  by decide +kernel

theorem lane12_16Table : hardAll true 76 (0) [] = true :=
  by decide +kernel

theorem lane12_16Codes0 : codesOn true 76 (0) 0 4 lane12_16Cuts = true :=
  by decide +kernel

theorem lane12_16Codes : codes true 76 (0) lane12_16Cuts = true :=
  codes_all (n := 4) lane12_16Codes0 (by decide +kernel)

end AsIf.Trigamma
