import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from 2^-22 to 2^33, part 6, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def right52_0Cuts : Marks := [([], [(96024, 1266302209, 26), (215174, 1265851132, 18), (258479, 1265691791, 16), (393431, 1265210259, 7), (407914, 1265159894, 7)]),
  ([], [(548694, 1264683015, 30), (611913, 1264476111, 26), (824438, 1263811508, 13), (841831, 1263759139, 12)]),
  ([], [(1522843, 1261920400, 3)]),
  ([], [(1579969, 1261783056, 31)]),
  ([(16, .cols .cell .cell)], []),
  ([], [(2888960, 1259185175, 15), (3089352, 1258863878, 3)]),
  ([], [(3188538, 1258710986, 29)]),
  ([], [(3884035, 1257190645, 18), (3963338, 1256989994, 14), (4111647, 1256624944, 5), (4171685, 1256480829, 1)])]

theorem right52_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 378, byValue 18⟩ (above 90 14 10) 5 (unitN 52) (unitS 52) (2^23) 19 14 14 [(0, 13),
  (0, 14)] [] right52_0Cuts 0 8 = true :=
  by decide +kernel

theorem right52_0Table : hardAll false 52 (0) [] = true :=
  by decide +kernel

theorem right52_0Codes0 : codesOn false 52 (0) 0 18 right52_0Cuts = true :=
  by decide +kernel

theorem right52_0Codes : codes false 52 (0) right52_0Cuts = true :=
  codes_all (n := 18) right52_0Codes0 (by decide +kernel)

def right52_1Cuts : Marks := [([], [(4543580, 1255632394, 10)]),
  ([], []),
  ([], [(5320825, 1254076911, 27)]),
  ([], [(5781364, 1253273564, 31)]),
  ([], [(6390452, 1252324245, 25)]),
  ([], [(6826494, 1251713512, 31), (6831729, 1251706497, 31), (6864537, 1251662699, 29)]),
  ([], []),
  ([], [])]

theorem right52_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 378, byValue 18⟩ (above 90 14 10) 5 (unitN 52) (unitS 52) (2^23) 19 14 14 [(0, 14)] []
  right52_1Cuts 8 16 = true :=
  by decide +kernel

theorem right52_1Table : hardAll false 52 (0) [] = true :=
  by decide +kernel

theorem right52_1Codes0 : codesOn false 52 (0) 0 7 right52_1Cuts = true :=
  by decide +kernel

theorem right52_1Codes : codes false 52 (0) right52_1Cuts = true :=
  codes_all (n := 7) right52_1Codes0 (by decide +kernel)

def right53_0Cuts : Marks := [([(31, .cols .cell .cell)], [(39552, 1249745503, 29), (54470, 1249686823, 28), (105950, 1249486695, 25), (246346, 1248958982, 16), (264318,
  1248893277, 15), (307821, 1248735918, 13)]),
  ([], [(624771, 1247657350, 25), (686074, 1247461676, 22), (762244, 1247224003, 17), (892502, 1246831039, 9), (953366, 1246653033, 5)]),
  ([], [(1084347, 1246281530, 29), (1143666, 1246118299, 26), (1241752, 1245854980, 20), (1318376, 1245654806, 15), (1325499, 1245636437, 15)]),
  ([], []),
  ([], [(2455306, 1243165240, 10), (2512310, 1243060512, 6)]),
  ([], [(2979501, 1242260691, 10)]),
  ([], [(3544254, 1241318917, 7)]),
  ([], [])]

theorem right53_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 376, byValue 18⟩ (above 90 14 10) 5 (unitN 53) (unitS 53) (2^23) 19 14 14 [(0, 13),
  (0, 14)] [] right53_0Cuts 0 8 = true :=
  by decide +kernel

theorem right53_0Table : hardAll false 53 (0) [] = true :=
  by decide +kernel

theorem right53_0Codes0 : codesOn false 53 (0) 0 20 right53_0Cuts = true :=
  by decide +kernel

theorem right53_0Codes : codes false 53 (0) right53_0Cuts = true :=
  codes_all (n := 20) right53_0Codes0 (by decide +kernel)

def right53_1Cuts : Marks := [([], [(4278476, 1239452328, 26)]),
  ([], []),
  ([], [(5391338, 1237171462, 22), (5592847, 1236815614, 10), (5700273, 1236632117, 4), (5702108, 1236629018, 3)]),
  ([], []),
  ([], [(6546704, 1235322030, 16)]),
  ([], [(6827160, 1234935413, 31), (6902074, 1234835726, 26)]),
  ([], []),
  ([], [(7920061, 1233614322, 28)])]

theorem right53_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 376, byValue 18⟩ (above 90 14 10) 5 (unitN 53) (unitS 53) (2^23) 19 14 14 [(0, 14)] []
  right53_1Cuts 8 16 = true :=
  by decide +kernel

theorem right53_1Table : hardAll false 53 (0) [] = true :=
  by decide +kernel

theorem right53_1Codes0 : codesOn false 53 (0) 0 9 right53_1Cuts = true :=
  by decide +kernel

theorem right53_1Codes : codes false 53 (0) right53_1Cuts = true :=
  codes_all (n := 9) right53_1Codes0 (by decide +kernel)

end AsIf.Trigamma
