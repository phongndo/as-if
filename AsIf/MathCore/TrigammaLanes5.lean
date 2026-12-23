import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 5, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane0_5Cuts : Marks := [([(22, .cell)], [(3148899, 1093696194, 31), (3154827, 1093674279, 31), (3184384, 1093567663, 30), (3390274, 1092938543, 24), (3443309, 1092805961,
  22), (3473511, 1092735427, 21), (3492353, 1092693204, 21), (3517842, 1092638220, 20), (3586486, 1092502033, 18), (3661755, 1092371902, 16),
  (3865353, 1092114057, 10), (3885054, 1092096058, 9), (3885472, 1092095689, 9), (3953234, 1092042883, 7), (3976353, 1092028027, 6), (3984686,
  1092023064, 6), (4056470, 1091988809, 4), (4121894, 1091970752, 2), (4176118, 1091965228, 0)])]

theorem lane0_5Sweep : slices ⟨90, 528, 211, 116, 7, 23, 658, byLoss 142⟩ (poles 90 7) (bulk 90 12 10) (slow 90 24 9) 6 15 7 6 32767 0 1 3145728 20
  4194304 [(0, 15)] [(15, 32)] [] lane0_5Cuts 0 1 = true :=
  by decide +kernel

theorem lane0_5Table : hardAll true 64 (0) [] = true :=
  by decide +kernel

theorem lane0_5Codes0 : codesOn true 64 (0) 0 19 lane0_5Cuts = true :=
  by decide +kernel

theorem lane0_5Codes : codes true 64 (0) lane0_5Cuts = true :=
  codes_all (n := 19) lane0_5Codes0 (by decide +kernel)

def lane0_6Cuts : Marks := [([], [(4196850, 1091965369, 31), (4533703, 1092144137, 21), (4624596, 1092251159, 18), (4700072, 1092360165, 16), (4945546, 1092850993, 9)])]

theorem lane0_6Sweep : slices ⟨90, 528, 211, 116, 7, 23, 658, byLoss 142⟩ (poles 90 7) (bulk 90 12 10) (slow 90 24 9) 6 15 7 6 32767 0 1 4194304 20
  5242880 [(0, 15)] [(15, 32)] [] lane0_6Cuts 0 1 = true :=
  by decide +kernel

theorem lane0_6Table : hardAll true 64 (0) [] = true :=
  by decide +kernel

theorem lane0_6Codes0 : codesOn true 64 (0) 0 5 lane0_6Cuts = true :=
  by decide +kernel

theorem lane0_6Codes : codes true 64 (0) lane0_6Cuts = true :=
  codes_all (n := 5) lane0_6Codes0 (by decide +kernel)

def lane0_7Cuts : Marks := [([], [(5297551, 1093985062, 30), (5381911, 1094349071, 27), (5783839, 1096755074, 15), (5887988, 1097612623, 12), (6120017, 1099461790, 5), (6215061,
  1100077912, 2)])]

theorem lane0_7Sweep : slices ⟨90, 528, 211, 116, 7, 23, 658, byLoss 142⟩ (poles 90 7) (bulk 90 13 10) (slow 90 24 9) 6 15 7 6 32767 0 1 5242880 20
  6291456 [(0, 15)] [(15, 32)] [] lane0_7Cuts 0 1 = true :=
  by decide +kernel

theorem lane0_7Table : hardAll true 64 (0) [] = true :=
  by decide +kernel

theorem lane0_7Codes0 : codesOn true 64 (0) 0 6 lane0_7Cuts = true :=
  by decide +kernel

theorem lane0_7Codes : codes true 64 (0) lane0_7Cuts = true :=
  codes_all (n := 6) lane0_7Codes0 (by decide +kernel)

end AsIf.Trigamma
