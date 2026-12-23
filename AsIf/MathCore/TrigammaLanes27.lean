import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 27, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane4_14Cuts : Marks := [([], [(267776, 1092429633, 1)]),
  ([], []),
  ([], [(1326091, 1092512665, 1), (1347521, 1092944509, 0)]),
  ([], []),
  ([], []),
  ([], [(2887087, 1092436383, 1)]),
  ([], []),
  ([], [])]

theorem lane4_14Sweep : slices ⟨90, 198, 391, 206, 13, 19, 328, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 11 0) 6 15 13 6 32767 0 16 262144
  16 327680 [(0, 15)] [(15, 2)] [] lane4_14Cuts 0 8 = true :=
  by decide +kernel

theorem lane4_14Table : hardAll true 68 (0) [] = true :=
  by decide +kernel

theorem lane4_14Codes0 : codesOn true 68 (0) 0 4 lane4_14Cuts = true :=
  by decide +kernel

theorem lane4_14Codes : codes true 68 (0) lane4_14Cuts = true :=
  codes_all (n := 4) lane4_14Codes0 (by decide +kernel)

def lane4_15Cuts : Marks := [([], []),
  ([], [(5019759, 1093026385, 0)]),
  ([], []),
  ([], []),
  ([], [(6610499, 1093746216, 0)]),
  ([], [(7108638, 1092804047, 1)]),
  ([], []),
  ([], [(8185916, 1093879874, 0)])]

theorem lane4_15Sweep : slices ⟨90, 198, 391, 206, 13, 19, 328, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 11 0) 6 15 13 6 32767 0 16 262144
  16 327680 [(0, 15)] [(15, 2)] [4517354, 8176952] lane4_15Cuts 8 16 = true :=
  by decide +kernel

theorem lane4_15Table : hardAll true 68 (0) [4517354, 8176952] = true :=
  by decide +kernel

theorem lane4_15Codes0 : codesOn true 68 (0) 0 4 lane4_15Cuts = true :=
  by decide +kernel

theorem lane4_15Codes : codes true 68 (0) lane4_15Cuts = true :=
  codes_all (n := 4) lane4_15Codes0 (by decide +kernel)

def lane4_16Cuts : Marks := [([], []),
  ([], [(867239, 1095284685, 3)]),
  ([(2, .cols .cell .cell)], [(1379332, 1094391760, 3), (1409297, 1097078102, 1)]),
  ([(2, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([(1, .cols .cell .cell)], [(2972043, 1095985896, 2)]),
  ([(1, .cols .cell .cell)], []),
  ([], [(3998707, 1094273147, 3), (4016948, 1095644697, 2)])]

theorem lane4_16Sweep : slices ⟨90, 198, 367, 194, 13, 19, 328, byLoss 113⟩ (poles 90 13) (bulk 90 13 10) (slow 90 11 0) 5 14 13 5 16383 0 16 327680
  16 393216 [(0, 12), (0, 13), (0, 14)] [(14, 4)] [] lane4_16Cuts 0 8 = true :=
  by decide +kernel

theorem lane4_16Table : hardAll true 68 (0) [] = true :=
  by decide +kernel

theorem lane4_16Codes0 : codesOn true 68 (0) 0 6 lane4_16Cuts = true :=
  by decide +kernel

theorem lane4_16Codes : codes true 68 (0) lane4_16Cuts = true :=
  codes_all (n := 6) lane4_16Codes0 (by decide +kernel)

end AsIf.Trigamma
