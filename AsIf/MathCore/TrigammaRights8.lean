import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from 2^-22 to 2^33, part 8, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def right56_0Cuts : Marks := [([], [(269027, 1198544894, 15), (276764, 1198516780, 15), (329964, 1198325488, 11), (416544, 1198021555, 6), (448341, 1197912170, 4)]),
  ([], [(588109, 1197445057, 28), (646017, 1197257847, 24), (845700, 1196639084, 12), (892440, 1196499986, 9), (947445, 1196338961, 6)]),
  ([], [(1333742, 1195283996, 14)]),
  ([], [(1730149, 1194324572, 22), (1874474, 1194002558, 13)]),
  ([], [(2305647, 1193116973, 19), (2583848, 1192600149, 2)]),
  ([], []),
  ([], [(3529959, 1191027891, 8)]),
  ([], [])]

theorem right56_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 370, byValue 18⟩ (above 90 14 10) 5 (unitN 56) (unitS 56) (2^23) 19 14 14 [(0, 14)] []
  right56_0Cuts 0 8 = true :=
  by decide +kernel

theorem right56_0Table : hardAll false 56 (0) [] = true :=
  by decide +kernel

theorem right56_0Codes0 : codesOn false 56 (0) 0 16 right56_0Cuts = true :=
  by decide +kernel

theorem right56_0Codes : codes false 56 (0) right56_0Cuts = true :=
  codes_all (n := 16) right56_0Codes0 (by decide +kernel)

def right56_1Cuts : Marks := [([], []),
  ([], [(5207908, 1187178411, 2)]),
  ([], [(5536909, 1186582022, 14), (5608289, 1186458150, 9)]),
  ([], [(5840027, 1186068764, 27)]),
  ([], [(6784270, 1184662325, 1)]),
  ([], []),
  ([], []),
  ([], [(8356089, 1182827175, 1)])]

theorem right56_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 370, byValue 18⟩ (above 90 14 10) 5 (unitN 56) (unitS 56) (2^23) 19 14 14 [(0, 14)] []
  right56_1Cuts 8 16 = true :=
  by decide +kernel

theorem right56_1Table : hardAll false 56 (0) [] = true :=
  by decide +kernel

theorem right56_1Codes0 : codesOn false 56 (0) 0 6 right56_1Cuts = true :=
  by decide +kernel

theorem right56_1Codes : codes false 56 (0) right56_1Cuts = true :=
  codes_all (n := 6) right56_1Codes0 (by decide +kernel)

def right57_0Cuts : Marks := [([(32, .cols .cell (.cols .cell .cell))], [(30269, 1182674969, 30), (141443, 1182243616, 23), (159326, 1182175796, 22), (225130, 1181929869, 18),
  (338260, 1181520004, 11), (470328, 1181061249, 3)]),
  ([], [(541405, 1180822736, 30), (568821, 1180732251, 29), (625831, 1180546727, 25), (876388, 1179771549, 10)]),
  ([], [(1106418, 1179113232, 28), (1150081, 1178993622, 25), (1447096, 1178221797, 7)]),
  ([], [(1760089, 1177480667, 20), (1836554, 1177309872, 15)]),
  ([], []),
  ([], [(2916037, 1175256339, 14)]),
  ([(13, .cell)], []),
  ([], [(3677704, 1173848594, 31), (3738141, 1173687349, 27), (3801641, 1173520509, 23), (3832104, 1173441393, 22), (3896858, 1173275167, 18), (4137176,
  1172680639, 3)])]

theorem right57_0Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 368, byValue 18⟩ (above 90 14 10) 5 (unitN 57) (unitS 57) (2^23) 19 14 14 [(0, 12),
  (0, 13), (0, 14)] [] right57_0Cuts 0 8 = true :=
  by decide +kernel

theorem right57_0Table : hardAll false 57 (0) [] = true :=
  by decide +kernel

theorem right57_0Codes0 : codesOn false 57 (0) 0 22 right57_0Cuts = true :=
  by decide +kernel

theorem right57_0Codes : codes false 57 (0) right57_0Cuts = true :=
  codes_all (n := 22) right57_0Codes0 (by decide +kernel)

def right57_1Cuts : Marks := [([], [(4219066, 1172485775, 30), (4271189, 1172363708, 27), (4413483, 1172038027, 18)]),
  ([], [(5033752, 1170737266, 12)]),
  ([], [(5595185, 1169706003, 10)]),
  ([], [(5821121, 1169325075, 28), (6084998, 1168902564, 12)]),
  ([], []),
  ([], []),
  ([], [(7468293, 1167021796, 24), (7549431, 1166926426, 19), (7766905, 1166677858, 5)]),
  ([], [])]

theorem right57_1Sweep : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 368, byValue 18⟩ (above 90 14 10) 5 (unitN 57) (unitS 57) (2^23) 19 14 14 [(0, 14)] []
  right57_1Cuts 8 16 = true :=
  by decide +kernel

theorem right57_1Table : hardAll false 57 (0) [] = true :=
  by decide +kernel

theorem right57_1Codes0 : codesOn false 57 (0) 0 10 right57_1Cuts = true :=
  by decide +kernel

theorem right57_1Codes : codes false 57 (0) right57_1Cuts = true :=
  codes_all (n := 10) right57_1Codes0 (by decide +kernel)

end AsIf.Trigamma
