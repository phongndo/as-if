import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from 2^-22 to 2^33, part 2, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def right44_0Cuts : Marks := [([], [(3239, 1400884587, 31), (22239, 1400808932, 30), (87038, 1400554729, 26), (111714, 1400459450, 25), (214622, 1400070906, 18), (262284,
  1399895630, 15), (427325, 1399310508, 5), (517009, 1399006103, 0)]),
  ([], [(554863, 1398880359, 30), (602283, 1398725073, 27), (724396, 1398336293, 19)]),
  ([], [(1073396, 1397306939, 30), (1106521, 1397215092, 28), (1152963, 1397087929, 25), (1292628, 1396716477, 17), (1309258, 1396673315, 16), (1325215,
  1396632107, 15), (1392200, 1396461316, 11), (1480100, 1396242454, 5)]),
  ([], [(1821572, 1395445182, 16), (1822912, 1395442209, 16)]),
  ([], []),
  ([], [(2823114, 1393512255, 19)]),
  ([], [(3269655, 1392806564, 24), (3617261, 1392112790, 3), (3663397, 1391987614, 0)]),
  ([], [(4051369, 1390989463, 8), (4082672, 1390912965, 6)])]

theorem right44_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 394, byValue 18⟩ (above 90 14 10) 5 (unitN 44) (unitS 44) (2^23) 19 14 14 [(0, 14)]
  [375857] right44_0Cuts 0 8 = true :=
  by decide +kernel

theorem right44_0Table : hardAll false 44 (0) [375857] = true :=
  by decide +kernel

theorem right44_0Codes0 : codesOn false 44 (0) 0 27 right44_0Cuts = true :=
  by decide +kernel

theorem right44_0Codes : codes false 44 (0) right44_0Cuts = true :=
  codes_all (n := 27) right44_0Codes0 (by decide +kernel)

def right44_1Cuts : Marks := [([], [(4328988, 1390330595, 23), (4431884, 1390097197, 17)]),
  ([], []),
  ([], [(5607105, 1387785946, 9)]),
  ([], [(6040794, 1387072233, 15), (6091785, 1386992505, 12)]),
  ([], [(6580252, 1386269567, 14)]),
  ([], []),
  ([], [(7599734, 1384968539, 16), (7694581, 1384859916, 10)]),
  ([], [(8075792, 1384442107, 19), (8342533, 1384166585, 2)])]

theorem right44_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 394, byValue 18⟩ (above 90 14 10) 5 (unitN 44) (unitS 44) (2^23) 19 14 14 [(0, 14)] []
  right44_1Cuts 8 16 = true :=
  by decide +kernel

theorem right44_1Table : hardAll false 44 (0) [] = true :=
  by decide +kernel

theorem right44_1Codes0 : codesOn false 44 (0) 0 10 right44_1Cuts = true :=
  by decide +kernel

theorem right44_1Codes : codes false 44 (0) right44_1Cuts = true :=
  codes_all (n := 10) right44_1Codes0 (by decide +kernel)

def right45_0Cuts : Marks := [([(31, .cell)], [(124009, 1383635071, 24), (235944, 1383214919, 17), (244135, 1383184815, 17), (429197, 1382526843, 5), (467131, 1382397040, 3)]),
  ([], []),
  ([], []),
  ([], [(1876576, 1378546927, 13), (1904410, 1378486414, 11)]),
  ([], [(2398183, 1377489578, 13)]),
  ([], [(3047525, 1376370060, 5), (3105997, 1376278454, 2)]),
  ([], []),
  ([], [(3938573, 1374492748, 15), (3998909, 1374341752, 11)])]

theorem right45_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 392, byValue 18⟩ (above 90 14 10) 5 (unitN 45) (unitS 45) (2^23) 19 14 14 [(0, 14)] []
  right45_0Cuts 0 8 = true :=
  by decide +kernel

theorem right45_0Table : hardAll false 45 (0) [] = true :=
  by decide +kernel

theorem right45_0Codes0 : codesOn false 45 (0) 0 12 right45_0Cuts = true :=
  by decide +kernel

theorem right45_0Codes : codes false 45 (0) right45_0Cuts = true :=
  codes_all (n := 12) right45_0Codes0 (by decide +kernel)

def right45_1Cuts : Marks := [([], [(4418826, 1373349289, 18)]),
  ([(26, .cols .cell .cell)], [(4927672, 1372270191, 19), (5198530, 1371744590, 2)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [(6903723, 1369051263, 26), (7080823, 1368821403, 15)]),
  ([], [(7388682, 1368440097, 29)]),
  ([], [(7960668, 1367787992, 26), (7974887, 1367772648, 25), (8232383, 1367501538, 9)])]

theorem right45_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 392, byValue 18⟩ (above 90 14 10) 5 (unitN 45) (unitS 45) (2^23) 19 14 14 [(0, 13),
  (0, 14)] [] right45_1Cuts 8 16 = true :=
  by decide +kernel

theorem right45_1Table : hardAll false 45 (0) [] = true :=
  by decide +kernel

theorem right45_1Codes0 : codesOn false 45 (0) 0 9 right45_1Cuts = true :=
  by decide +kernel

theorem right45_1Codes : codes false 45 (0) right45_1Cuts = true :=
  codes_all (n := 9) right45_1Codes0 (by decide +kernel)

end AsIf.Trigamma
