import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 92, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane12_10Cuts : Marks := [([], []),
  ([], [(294092, 1093562690, 0)]),
  ([], [(554042, 1092561578, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1684521, 1092520294, 1), (1821900, 1093562727, 0)]),
  ([], []),
  ([], []),
  ([], [(2462845, 1092869294, 1)]),
  ([], []),
  ([], []),
  ([], [(3388669, 1094209056, 0)]),
  ([], []),
  ([], []),
  ([], [])]

theorem lane12_10Sweep : slices ⟨90, 153, 319, 170, 13, 11, 283, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 9 0) 9 7 13 9 260223 7 4096 1024 8
  1280 [(7, 7)] [(7, 2)] [] lane12_10Cuts 0 16 = true :=
  by decide +kernel

theorem lane12_10Table : hardAll true 76 (0) [] = true :=
  by decide +kernel

theorem lane12_10Codes0 : codesOn true 76 (0) 0 6 lane12_10Cuts = true :=
  by decide +kernel

theorem lane12_10Codes : codes true 76 (0) lane12_10Cuts = true :=
  codes_all (n := 6) lane12_10Codes0 (by decide +kernel)

def lane12_11Cuts : Marks := [([], [(4424849, 1093008675, 0)]),
  ([], [(4465871, 1093597135, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(5612586, 1092522385, 1)]),
  ([], []),
  ([], []),
  ([], [(6528019, 1092488115, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem lane12_11Sweep : slices ⟨90, 153, 319, 170, 13, 11, 283, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 9 0) 9 7 13 9 260223 7 4096 1024 8
  1280 [(7, 7)] [(7, 2)] [] lane12_11Cuts 16 32 = true :=
  by decide +kernel

theorem lane12_11Table : hardAll true 76 (0) [] = true :=
  by decide +kernel

theorem lane12_11Codes0 : codesOn true 76 (0) 0 4 lane12_11Cuts = true :=
  by decide +kernel

theorem lane12_11Codes : codes true 76 (0) lane12_11Cuts = true :=
  codes_all (n := 4) lane12_11Codes0 (by decide +kernel)

def lane12_12Cuts : Marks := [([], [(175553, 1099200402, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1363369, 1098508438, 0)]),
  ([], []),
  ([(1, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([(1, .cols (.cols (.cols .cell .cell) .cell) .cell)], []),
  ([(1, .cols .cell (.cols .cell .cell))], [(3284285, 1095371080, 1)]),
  ([], [(3429775, 1097579136, 0)]),
  ([], [(3923219, 1094563683, 1)]),
  ([], [])]

theorem lane12_12Sweep : slices ⟨90, 153, 319, 170, 16, 11, 283, byLoss 113⟩ (poles 90 16) (bulk 90 13 10) (slow 90 9 0) 9 7 16 9 260223 7 4096 1280 8
  1536 [(7, 4), (7, 5), (7, 6), (7, 7)] [(7, 2)] [] lane12_12Cuts 0 16 = true :=
  by decide +kernel

theorem lane12_12Table : hardAll true 76 (0) [] = true :=
  by decide +kernel

theorem lane12_12Codes0 : codesOn true 76 (0) 0 5 lane12_12Cuts = true :=
  by decide +kernel

theorem lane12_12Codes : codes true 76 (0) lane12_12Cuts = true :=
  codes_all (n := 5) lane12_12Codes0 (by decide +kernel)

end AsIf.Trigamma
