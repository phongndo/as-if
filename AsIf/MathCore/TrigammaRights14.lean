import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from 2^-22 to 2^33, part 14, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def right68_0Cuts : Marks := [([], [(77909, 1031984241, 27), (374135, 1031572512, 9)]),
  ([], []),
  ([], []),
  ([], [(1584266, 1029511039, 31)]),
  ([], [(2506321, 1028255071, 7)]),
  ([], []),
  ([], [(3621447, 1026999369, 2)]),
  ([], [])]

theorem right68_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 22⟩ (above 90 14 0) 5 (unitN 68) (unitS 68) (2^23) 19 14 14 [(0, 14)] []
  right68_0Cuts 0 8 = true :=
  by decide +kernel

theorem right68_0Table : hardAll false 68 (0) [] = true :=
  by decide +kernel

theorem right68_0Codes0 : codesOn false 68 (0) 0 5 right68_0Cuts = true :=
  by decide +kernel

theorem right68_0Codes : codes false 68 (0) right68_0Cuts = true :=
  codes_all (n := 5) right68_0Codes0 (by decide +kernel)

def right68_1Cuts : Marks := [([], [(4549985, 1026122266, 10)]),
  ([], [(5012478, 1025731626, 14)]),
  ([(20, .cols .cell .cell)], [(5600152, 1025273212, 10), (5670341, 1025221071, 5), (5726632, 1025179636, 2)]),
  ([], [(5775581, 1025143878, 31), (6133246, 1024890047, 9)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7986332, 1023755315, 24), (8112763, 1023687330, 16)])]

theorem right68_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 22⟩ (above 90 14 0) 5 (unitN 68) (unitS 68) (2^23) 19 14 14 [(0, 13), (0,
  14)] [] right68_1Cuts 8 16 = true :=
  by decide +kernel

theorem right68_1Table : hardAll false 68 (0) [] = true :=
  by decide +kernel

theorem right68_1Codes0 : codesOn false 68 (0) 0 9 right68_1Cuts = true :=
  by decide +kernel

theorem right68_1Codes : codes false 68 (0) right68_1Cuts = true :=
  codes_all (n := 9) right68_1Codes0 (by decide +kernel)

def right69_0Cuts : Marks := [([(23, .cell)], [(481614, 1022736006, 2)]),
  ([], [(542253, 1022625058, 30)]),
  ([], [(1237191, 1021454718, 20), (1319490, 1021327365, 15)]),
  ([], [(1920605, 1020459621, 10)]),
  ([], [(2099489, 1020220837, 31)]),
  ([], [(2641128, 1019545617, 30)]),
  ([], [(3464691, 1018638497, 12)]),
  ([], [])]

theorem right69_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 69) (unitS 69) (2^23) 19 14 14 [(0, 14)] []
  right69_0Cuts 0 8 = true :=
  by decide +kernel

theorem right69_0Table : hardAll false 69 (0) [] = true :=
  by decide +kernel

theorem right69_0Codes0 : codesOn false 69 (0) 0 8 right69_0Cuts = true :=
  by decide +kernel

theorem right69_0Codes : codes false 69 (0) right69_0Cuts = true :=
  codes_all (n := 8) right69_0Codes0 (by decide +kernel)

def right69_1Cuts : Marks := [([], [(4682565, 1017508661, 2)]),
  ([], [(5129001, 1017145985, 6)]),
  ([], [(5379282, 1016953048, 23)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7838128, 1015376580, 1)]),
  ([], [])]

theorem right69_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 69) (unitS 69) (2^23) 19 14 14 [(0, 14)] []
  right69_1Cuts 8 16 = true :=
  by decide +kernel

theorem right69_1Table : hardAll false 69 (0) [] = true :=
  by decide +kernel

theorem right69_1Codes0 : codesOn false 69 (0) 0 4 right69_1Cuts = true :=
  by decide +kernel

theorem right69_1Codes : codes false 69 (0) right69_1Cuts = true :=
  codes_all (n := 4) right69_1Codes0 (by decide +kernel)

def right70_0Cuts : Marks := [([(29, .cols .cell .cell)], [(362227, 1014448149, 9)]),
  ([], [(605525, 1014006623, 27), (841104, 1013601444, 12)]),
  ([], [(1231379, 1012974165, 20)]),
  ([], []),
  ([], [(2233944, 1011575362, 23), (2621339, 1011103501, 0)]),
  ([], [(2812945, 1010882252, 20), (2858603, 1010830648, 17)]),
  ([], [(3565314, 1010082466, 6)]),
  ([], [(3901650, 1009756772, 17), (4187368, 1009493853, 0)])]

theorem right70_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 70) (unitS 70) (2^23) 19 14 14 [(0, 13), (0,
  14)] [] right70_0Cuts 0 8 = true :=
  by decide +kernel

theorem right70_0Table : hardAll false 70 (0) [] = true :=
  by decide +kernel

theorem right70_0Codes0 : codesOn false 70 (0) 0 11 right70_0Cuts = true :=
  by decide +kernel

theorem right70_0Codes : codes false 70 (0) right70_0Cuts = true :=
  codes_all (n := 11) right70_0Codes0 (by decide +kernel)

end AsIf.Trigamma
