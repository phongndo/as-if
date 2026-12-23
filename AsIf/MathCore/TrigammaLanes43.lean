import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 43, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane6_16Cuts : Marks := [([], [(80315, 1093878833, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(1519315, 1093369272, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(3999006, 1092478635, 1)])]

theorem lane6_16Sweep : slices ⟨90, 156, 343, 182, 13, 17, 286, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 9 0) 9 13 13 9 139263 1 64 65536 14
  81920 [(1, 13)] [(13, 2)] [721734] lane6_16Cuts 0 16 = true :=
  by decide +kernel

theorem lane6_16Table : hardAll true 70 (0) [721734] = true :=
  by decide +kernel

theorem lane6_16Codes0 : codesOn true 70 (0) 0 3 lane6_16Cuts = true :=
  by decide +kernel

theorem lane6_16Codes : codes true 70 (0) lane6_16Cuts = true :=
  codes_all (n := 3) lane6_16Codes0 (by decide +kernel)

def lane6_17Cuts : Marks := [([], []),
  ([], []),
  ([], [(4793138, 1092967146, 0)]),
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
  ([], [(7805860, 1092774497, 1)]),
  ([], []),
  ([], [(8325614, 1092509784, 1)])]

theorem lane6_17Sweep : slices ⟨90, 156, 343, 182, 13, 17, 286, byLoss 113⟩ (poles 90 13) (bulk 90 12 10) (slow 90 9 0) 9 13 13 9 139263 1 64 65536 14
  81920 [(1, 13)] [(13, 2)] [] lane6_17Cuts 16 32 = true :=
  by decide +kernel

theorem lane6_17Table : hardAll true 70 (0) [] = true :=
  by decide +kernel

theorem lane6_17Codes0 : codesOn true 70 (0) 0 3 lane6_17Cuts = true :=
  by decide +kernel

theorem lane6_17Codes : codes true 70 (0) lane6_17Cuts = true :=
  codes_all (n := 3) lane6_17Codes0 (by decide +kernel)

def lane6_18Cuts : Marks := [([], []),
  ([], []),
  ([(1, .cols (.cols .cell .cell) .cell)], [(610603, 1095524259, 2)]),
  ([], []),
  ([(2, .cols .cell (.cols .cell .cell))], []),
  ([(2, .cols .cell .cell)], [(1534694, 1098595094, 1)]),
  ([(1, .cols .cell .cell)], [(1665003, 1098146352, 1), (1666006, 1098742698, 1)]),
  ([], []),
  ([], [(2312626, 1094908658, 3)]),
  ([], []),
  ([], [(2839680, 1095836216, 2)]),
  ([(1, .cols (.cols (.cols .cell .cell) .cell) .cell)], []),
  ([(4, .cols .cell .cell)], []),
  ([], []),
  ([], [(3894188, 1098719127, 1)]),
  ([], [(4148582, 1095204426, 3)])]

theorem lane6_18Sweep : slices ⟨90, 169, 319, 170, 13, 17, 299, byLoss 113⟩ (poles 90 13) (bulk 90 13 10) (slow 90 9 0) 9 12 13 9 135167 1 64 81920 14
  98304 [(1, 9), (1, 10), (1, 11), (1, 12)] [(12, 4)] [] lane6_18Cuts 0 16 = true :=
  by decide +kernel

theorem lane6_18Table : hardAll true 70 (0) [] = true :=
  by decide +kernel

theorem lane6_18Codes0 : codesOn true 70 (0) 0 8 lane6_18Cuts = true :=
  by decide +kernel

theorem lane6_18Codes : codes true 70 (0) lane6_18Cuts = true :=
  codes_all (n := 8) lane6_18Codes0 (by decide +kernel)

end AsIf.Trigamma
