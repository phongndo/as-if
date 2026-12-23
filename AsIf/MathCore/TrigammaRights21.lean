import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from 2^-22 to 2^33, part 21, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def right85_0Cuts : Marks := [([(32, .cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell))
  .cell) .cell) .cell) .cell) .cell) .cell) .cell) .cell) .cell) (.cols .cell .cell)) (.cols .cell .cell))], [(2, 889192448, 31), (91314, 889011791,
  26), (432405, 888370034, 5), (511047, 888229049, 0)]),
  ([], [(638130, 888006415, 25), (791174, 887746480, 15), (981573, 887434954, 4)]),
  ([], [(1087755, 887266659, 29), (1101443, 887245239, 28), (1223597, 887056775, 21), (1372423, 886833536, 12), (1498065, 886650306, 4)]),
  ([], [(1599387, 886505899, 30), (1829553, 886188504, 16)]),
  ([], [(2102227, 885830515, 31), (2153939, 885764711, 28), (2247929, 885646748, 22), (2507937, 885331024, 6), (2583430, 885242158, 2)]),
  ([], [(2828212, 884962239, 19), (2853859, 884933615, 17), (2954089, 884822996, 11), (3035018, 884735096, 6)]),
  ([], [(3275154, 884481452, 24)]),
  ([], [(3689109, 884067890, 30)])]

theorem right85_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 85) (unitS 85) (2^23) 19 14 14 [(0, 0), (0,
  1), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 14)] [2796206] right85_0Cuts 0 8 = true :=
  by decide +kernel

theorem right85_0Table : hardAll false 85 (0) [2796206] = true :=
  by decide +kernel

theorem right85_0Codes0 : codesOn false 85 (0) 0 25 right85_0Cuts = true :=
  by decide +kernel

theorem right85_0Codes : codes false 85 (0) right85_0Cuts = true :=
  codes_all (n := 25) right85_0Codes0 (by decide +kernel)

def right85_1Cuts : Marks := [([], [(4260035, 883541920, 27), (4341189, 883470986, 23), (4613938, 883239075, 6), (4626642, 883228510, 5)]),
  ([], [(5033170, 882900990, 12), (5209351, 882765132, 2), (5225018, 882753221, 1)]),
  ([], [(5286939, 882706411, 29), (5299471, 882696989, 28), (5397799, 882623657, 22), (5520709, 882533450, 15)]),
  ([], [(6038495, 882170309, 15), (6194859, 882065715, 5), (6200274, 882062134, 5)]),
  ([], [(6313079, 881988113, 30), (6370957, 881950574, 27), (6444149, 881903522, 22), (6554058, 881833732, 15), (6655954, 881769942, 9)]),
  ([], [(7110345, 881495684, 14), (7228359, 881427065, 6)]),
  ([], [(7344115, 881360759, 31), (7350845, 881356934, 31), (7405329, 881326088, 28)]),
  ([(1, .cols .cell (.cols .cell .cell))], [(8139321, 880930364, 15), (8258049, 880869632, 7), (8388607, 880803842, 0)])]

theorem right85_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 85) (unitS 85) (2^23) 19 14 14 [(0, 12), (0,
  13), (0, 14)] [] right85_1Cuts 8 16 = true :=
  by decide +kernel

theorem right85_1Table : hardAll false 85 (0) [] = true :=
  by decide +kernel

theorem right85_1Codes0 : codesOn false 85 (0) 0 27 right85_1Cuts = true :=
  by decide +kernel

theorem right85_1Codes : codes false 85 (0) right85_1Cuts = true :=
  codes_all (n := 27) right85_1Codes0 (by decide +kernel)

def right86_0Cuts : Marks := [([(32, .cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) .cell)
  .cell) .cell) .cell) .cell) .cell) .cell) .cell) .cell) .cell) (.cols .cell .cell)) .cell)], [(1, 880803840, 31), (63111, 880678562, 28), (91313,
  880623183, 26), (328080, 880172378, 11), (430224, 879985370, 5), (432404, 879981426, 5)]),
  ([], [(638129, 879617807, 25), (714994, 879486164, 20), (791173, 879357872, 15), (981572, 879046346, 4)]),
  ([], [(1101442, 878856631, 28), (1223596, 878668167, 21), (1372422, 878444928, 12), (1498064, 878261698, 4)]),
  ([], [(1599386, 878117292, 30)]),
  ([], [(2102226, 877441907, 31), (2153938, 877376104, 28), (2583429, 876853550, 2)]),
  ([], [(2796205, 876609535, 21), (2828211, 876573631, 19), (2853858, 876545008, 17), (3035017, 876346488, 6)]),
  ([], [(3275153, 876092844, 24)]),
  ([], [])]

theorem right86_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 86) (unitS 86) (2^23) 19 14 14 [(0, 0), (0,
  2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 13), (0, 14)] [511046, 1087754, 1829552, 2247928, 2507936,
  2954088, 3689108] right86_0Cuts 0 8 = true :=
  by decide +kernel

theorem right86_0Table : hardAll false 86 (0) [511046, 1087754, 1829552, 2247928, 2507936, 2954088, 3689108] = true :=
  by decide +kernel

theorem right86_0Codes0 : codesOn false 86 (0) 0 23 right86_0Cuts = true :=
  by decide +kernel

theorem right86_0Codes : codes false 86 (0) right86_0Cuts = true :=
  codes_all (n := 23) right86_0Codes0 (by decide +kernel)

end AsIf.Trigamma
