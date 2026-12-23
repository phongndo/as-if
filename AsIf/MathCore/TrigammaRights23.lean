import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from 2^-22 to 2^33, part 23, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def right89_0Cuts : Marks := [([], []),
  ([], [(807059, 854165562, 14), (991049, 853865346, 3)]),
  ([], []),
  ([], [(1706786, 852801562, 23), (1817452, 852650400, 17), (1929310, 852500905, 10)]),
  ([], [(2120035, 852253346, 30), (2489856, 851798058, 8), (2532636, 851747381, 5)]),
  ([], []),
  ([], [(3318964, 850881865, 21)]),
  ([], [])]

theorem right89_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 89) (unitS 89) (2^23) 19 14 14 [(0, 14)]
  [3424166] right89_0Cuts 0 8 = true :=
  by decide +kernel

theorem right89_0Table : hardAll false 89 (0) [3424166] = true :=
  by decide +kernel

theorem right89_0Codes0 : codesOn false 89 (0) 0 9 right89_0Cuts = true :=
  by decide +kernel

theorem right89_0Codes : codes false 89 (0) right89_0Cuts = true :=
  codes_all (n := 9) right89_0Codes0 (by decide +kernel)

def right89_1Cuts : Marks := [([], [(4292293, 849959182, 26)]),
  ([], []),
  ([], [(5399322, 849068096, 22)]),
  ([], []),
  ([], [(6637724, 848226857, 10)]),
  ([], [(7215992, 847879774, 7)]),
  ([], []),
  ([], [(8000351, 847448136, 23), (8223557, 847332753, 10)])]

theorem right89_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 89) (unitS 89) (2^23) 19 14 14 [(0, 14)] []
  right89_1Cuts 8 16 = true :=
  by decide +kernel

theorem right89_1Table : hardAll false 89 (0) [] = true :=
  by decide +kernel

theorem right89_1Codes0 : codesOn false 89 (0) 0 6 right89_1Cuts = true :=
  by decide +kernel

theorem right89_1Codes : codes false 89 (0) right89_1Cuts = true :=
  codes_all (n := 6) right89_1Codes0 (by decide +kernel)

def right90_0Cuts : Marks := [([], [(98933, 847053849, 25), (377253, 846527374, 8), (447827, 846399145, 4)]),
  ([], []),
  ([], [(1398103, 844852661, 10)]),
  ([], [(1926747, 844115686, 10)]),
  ([], [(2516581, 843377745, 6)]),
  ([], [(2646396, 843225925, 30)]),
  ([], [(3433987, 842376303, 14), (3602095, 842209410, 4), (3621668, 842190282, 2)]),
  ([], [(3869516, 841953352, 19), (4194302, 841657005, 0)])]

theorem right90_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 90) (unitS 90) (2^23) 19 14 14 [(0, 14)] []
  right90_0Cuts 0 8 = true :=
  by decide +kernel

theorem right90_0Table : hardAll false 90 (0) [] = true :=
  by decide +kernel

theorem right90_0Codes0 : codesOn false 90 (0) 0 12 right90_0Cuts = true :=
  by decide +kernel

theorem right90_0Codes : codes false 90 (0) right90_0Cuts = true :=
  codes_all (n := 12) right90_0Codes0 (by decide +kernel)

def right90_1Cuts : Marks := [([], [(4533748, 841363200, 11)]),
  ([], [(5142882, 840872931, 6)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7298503, 839443728, 2)]),
  ([], []),
  ([], [(7872263, 839127170, 31)])]

theorem right90_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 90) (unitS 90) (2^23) 19 14 14 [(0, 14)] []
  right90_1Cuts 8 16 = true :=
  by decide +kernel

theorem right90_1Table : hardAll false 90 (0) [] = true :=
  by decide +kernel

theorem right90_1Codes0 : codesOn false 90 (0) 0 4 right90_1Cuts = true :=
  by decide +kernel

theorem right90_1Codes : codes false 90 (0) right90_1Cuts = true :=
  codes_all (n := 4) right90_1Codes0 (by decide +kernel)

def right91_0Cuts : Marks := [([], [(53395, 838754685, 28), (293867, 838292958, 14)]),
  ([], [(989412, 837090749, 3)]),
  ([], []),
  ([], [(1795821, 835902473, 18), (1843304, 835838344, 15)]),
  ([], [(2533703, 834968906, 5), (2573523, 834922100, 2)]),
  ([], [(2897432, 834553634, 15)]),
  ([], [(3363482, 834059112, 18)]),
  ([], [(3697718, 833727940, 30), (3787383, 833642190, 24), (4003462, 833440645, 11)])]

theorem right91_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 19⟩ (above 90 14 0) 5 (unitN 91) (unitS 91) (2^23) 19 14 14 [(0, 14)] []
  right91_0Cuts 0 8 = true :=
  by decide +kernel

theorem right91_0Table : hardAll false 91 (0) [] = true :=
  by decide +kernel

theorem right91_0Codes0 : codesOn false 91 (0) 0 12 right91_0Cuts = true :=
  by decide +kernel

theorem right91_0Codes : codes false 91 (0) right91_0Cuts = true :=
  codes_all (n := 12) right91_0Codes0 (by decide +kernel)

end AsIf.Trigamma
