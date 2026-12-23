import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from 2^-22 to 2^33, part 24, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def right91_1Cuts : Marks := [([], []),
  ([], [(5156662, 832473741, 5), (5159292, 832471725, 5), (5170299, 832463291, 4)]),
  ([], [(5296107, 832367868, 28), (5531000, 832194320, 14)]),
  ([], []),
  ([], [(6339401, 831639356, 29)]),
  ([], [(6977727, 831242404, 22)]),
  ([], [(7696113, 830833346, 10)]),
  ([], [])]

theorem right91_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 91) (unitS 91) (2^23) 19 14 14 [(0, 14)]
  [5412973] right91_1Cuts 8 16 = true :=
  by decide +kernel

theorem right91_1Table : hardAll false 91 (0) [5412973] = true :=
  by decide +kernel

theorem right91_1Codes0 : codesOn false 91 (0) 0 8 right91_1Cuts = true :=
  by decide +kernel

theorem right91_1Codes : codes false 91 (0) right91_1Cuts = true :=
  codes_all (n := 8) right91_1Codes0 (by decide +kernel)

def right92_0Cuts : Marks := [([], [(286106, 829918853, 14), (304068, 829885329, 13)]),
  ([], [(714867, 829154730, 20), (809737, 828995281, 14)]),
  ([], [(1414551, 828051317, 9)]),
  ([], [(1651222, 827712891, 27), (1899225, 827374969, 12)]),
  ([], [(2139915, 827062234, 29), (2617310, 826482414, 0)]),
  ([], []),
  ([], []),
  ([], [])]

theorem right92_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 92) (unitS 92) (2^23) 19 14 14 [(0, 14)] []
  right92_0Cuts 0 8 = true :=
  by decide +kernel

theorem right92_0Table : hardAll false 92 (0) [] = true :=
  by decide +kernel

theorem right92_0Codes0 : codesOn false 92 (0) 0 9 right92_0Cuts = true :=
  by decide +kernel

theorem right92_0Codes : codes false 92 (0) right92_0Cuts = true :=
  codes_all (n := 9) right92_0Codes0 (by decide +kernel)

def right92_1Cuts : Marks := [([], [(4568683, 824556620, 9), (4603155, 824527800, 7)]),
  ([], [(5169800, 824075066, 4)]),
  ([], [(5515683, 823816851, 15)]),
  ([], [(6180868, 823354725, 6)]),
  ([], [(6814945, 822951857, 0)]),
  ([], []),
  ([], []),
  ([], [])]

theorem right92_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 92) (unitS 92) (2^23) 19 14 14 [(0, 14)]
  [7725386] right92_1Cuts 8 16 = true :=
  by decide +kernel

theorem right92_1Table : hardAll false 92 (0) [7725386] = true :=
  by decide +kernel

theorem right92_1Codes0 : codesOn false 92 (0) 0 6 right92_1Cuts = true :=
  by decide +kernel

theorem right92_1Codes : codes false 92 (0) right92_1Cuts = true :=
  codes_all (n := 6) right92_1Codes0 (by decide +kernel)

def right93_0Cuts : Marks := [([], [(271865, 821556923, 15), (479577, 821176299, 2)]),
  ([], []),
  ([], [(1048768, 820219145, 31), (1292353, 819843921, 17)]),
  ([], [(1596520, 819401078, 30)]),
  ([], [(2262531, 818519743, 21), (2329869, 818436730, 17)]),
  ([], [(2827359, 817854326, 19)]),
  ([], [(3597621, 817047967, 4)]),
  ([], [(3699896, 816948626, 30), (4082821, 816591161, 6)])]

theorem right93_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 93) (unitS 93) (2^23) 19 14 14 [(0, 14)] []
  right93_0Cuts 0 8 = true :=
  by decide +kernel

theorem right93_0Table : hardAll false 93 (0) [] = true :=
  by decide +kernel

theorem right93_0Codes0 : codesOn false 93 (0) 0 11 right93_0Cuts = true :=
  by decide +kernel

theorem right93_0Codes : codes false 93 (0) right93_0Cuts = true :=
  codes_all (n := 11) right93_0Codes0 (by decide +kernel)

def right93_1Cuts : Marks := [([], [(4669654, 816084027, 2)]),
  ([], [(5010901, 815809550, 14), (5039712, 815787016, 12)]),
  ([], [(5530503, 815417465, 14), (5730604, 815274168, 2)]),
  ([], [(5855553, 815186731, 26), (5940753, 815127985, 21)]),
  ([], []),
  ([], []),
  ([], [(7350366, 814248341, 31), (7384995, 814228711, 29)]),
  ([], [(7867066, 813964113, 31), (7923667, 813934072, 28), (8037985, 813874029, 21)])]

theorem right93_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 93) (unitS 93) (2^23) 19 14 14 [(0, 14)]
  [7271050] right93_1Cuts 8 16 = true :=
  by decide +kernel

theorem right93_1Table : hardAll false 93 (0) [7271050] = true :=
  by decide +kernel

theorem right93_1Codes0 : codesOn false 93 (0) 0 12 right93_1Cuts = true :=
  by decide +kernel

theorem right93_1Codes : codes false 93 (0) right93_1Cuts = true :=
  codes_all (n := 12) right93_1Codes0 (by decide +kernel)

end AsIf.Trigamma
