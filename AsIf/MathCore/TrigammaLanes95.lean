import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 95, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane12_17Cuts : Marks := [([(21, .cols .cell .cell), (26, .cols (.cols .cell .cell) .cell), (27, .cols .cell .cell), (28, .cols .cell .cell)], [(2136044, 1176757299, 12),
  (2297810, 1157115725, 17)]),
  ([(14, .cols .cell .cell), (15, .cols .cell .cell), (19, .cols .cell .cell), (25, .cols .cell .cell)], [(2961160, 1116678753, 27), (3145535,
  1122494049, 26)]),
  ([(15, .cols .cell .cell), (25, .cols .cell .cell), (26, .cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell), (27, .cols .cell .cell), (28,
  .cols .cell .cell)], [(3309492, 1144413542, 20)]),
  ([(17, .cols .cell .cell), (24, .cols .cell .cell), (27, .cols .cell .cell)], [(3940178, 1124982635, 25)])]

theorem lane12_17Sweep : slices ⟨90, 198, 411, 216, 16, 11, 328, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 11 0) 11 5 16 11 522271 8 4096
  1792 8 2048 [(8, 0), (8, 1), (8, 2), (8, 3), (8, 4), (8, 5)] [(5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane12_17Cuts 4 8 = true :=
  by decide +kernel

theorem lane12_17Table : hardAll true 76 (0) [] = true :=
  by decide +kernel

theorem lane12_17Codes0 : codesOn true 76 (0) 0 6 lane12_17Cuts = true :=
  by decide +kernel

theorem lane12_17Codes : codes true 76 (0) lane12_17Cuts = true :=
  codes_all (n := 6) lane12_17Codes0 (by decide +kernel)

def lane12_18Cuts : Marks := [([(20, .cols (.cols (.cols .cell .cell) .cell) .cell), (23, .cols .cell .cell), (26, .cols .cell .cell)], [(4280229, 1140778594, 21)]),
  ([(26, .cols (.cols .cell .cell) .cell), (28, .cols .cell .cell)], []),
  ([(18, .cols .cell (.cols .cell .cell)), (21, .cols .cell .cell), (25, .cols .cell .cell)], [(5488492, 1128451911, 24), (5765070, 1154621564, 18)]),
  ([(19, .cols .cell .cell), (25, .cols .cell .cell), (26, .cols (.cols (.cols .cell .cell) .cell) .cell), (27, .cols .cell .cell)], [(6088669,
  1163277162, 16)])]

theorem lane12_18Sweep : slices ⟨90, 198, 411, 216, 16, 11, 328, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 11 0) 11 5 16 11 522271 8 4096
  1792 8 2048 [(8, 0), (8, 1), (8, 2), (8, 3), (8, 4), (8, 5)] [(5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane12_18Cuts 8 12 = true :=
  by decide +kernel

theorem lane12_18Table : hardAll true 76 (0) [] = true :=
  by decide +kernel

theorem lane12_18Codes0 : codesOn true 76 (0) 0 4 lane12_18Cuts = true :=
  by decide +kernel

theorem lane12_18Codes : codes true 76 (0) lane12_18Cuts = true :=
  codes_all (n := 4) lane12_18Codes0 (by decide +kernel)

def lane12_19Cuts : Marks := [([(14, .cols .cell (.cols .cell .cell)), (23, .cols .cell .cell), (27, .cols .cell .cell), (28, .cols (.cols (.cols .cell .cell) .cell) .cell)], []),
  ([(16, .cols .cell .cell), (18, .cols (.cols .cell (.cols .cell .cell)) .cell), (22, .cols .cell (.cols .cell .cell)), (27, .cols .cell .cell)], []),
  ([(24, .cols .cell .cell), (26, .cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell)), (27, .cols .cell .cell)], [(7507771,
  1121901118, 26)]),
  ([], [])]

theorem lane12_19Sweep : slices ⟨90, 198, 411, 216, 16, 11, 328, byLoss 113⟩ (poles 90 16) (bulk 90 14 10) (slow 90 11 0) 11 5 16 11 522271 8 4096
  1792 8 2048 [(8, 0), (8, 1), (8, 2), (8, 3), (8, 4), (8, 5)] [(5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 8)] [] lane12_19Cuts 12 16 = true :=
  by decide +kernel

theorem lane12_19Table : hardAll true 76 (0) [] = true :=
  by decide +kernel

theorem lane12_19Codes0 : codesOn true 76 (0) 0 1 lane12_19Cuts = true :=
  by decide +kernel

theorem lane12_19Codes : codes true 76 (0) lane12_19Cuts = true :=
  codes_all (n := 1) lane12_19Codes0 (by decide +kernel)

end AsIf.Trigamma
